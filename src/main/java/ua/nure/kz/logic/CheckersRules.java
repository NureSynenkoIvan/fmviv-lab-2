package ua.nure.kz.logic;

/**
 * Pure rules engine for checkers (Ukrainian draughts).
 *
 * <p>This class intentionally has <b>no imports</b> and uses only primitive
 * arrays, so it can be loaded as a single self-contained file (its folder
 * contains only this file) without having to model Swing/AWT or any other
 * library. The Swing UI in {@code ua.nure.kz.CheckersApp} drives this engine.
 *
 * <p>Board encoding: a flat {@code int[64]} indexed by {@code row*8 + col}.
 * Row 0 is the top (Black's home rows), row 7 is the bottom (White's home rows).
 * Cell values:
 * <pre>
 *   0 = empty   1 = white man   2 = white king   3 = black man   4 = black king
 * </pre>
 * The promoted piece is a <i>king</i> ("дамка" in Ukrainian); the code keeps the
 * English term {@code KING} for the constants.
 *
 * <p>Ukrainian-draughts rules implemented here:
 * <ul>
 *   <li>Men step one square diagonally <b>forward</b> (White up, Black down).</li>
 *   <li>Men <b>capture in any diagonal direction</b> (forward and backward),
 *       jumping an adjacent enemy to the empty square just beyond.</li>
 *   <li>Kings are <b>flying</b>: they slide any number of empty squares along a
 *       diagonal, and capture by jumping a single distant enemy (only empty
 *       squares in between) to land on <i>any</i> empty square beyond it.</li>
 *   <li>Captures are mandatory and chain (multi-jump); the player is free to
 *       choose among available captures (no maximum-capture requirement).</li>
 *   <li>A man reaching the far row promotes; if it reaches that row <b>during a
 *       capture</b> it becomes a king at once and keeps capturing as a king.</li>
 * </ul>
 * Sides simply alternate — {@link #whiteTurn} flips each completed move.
 */
public class CheckersRules {

    public static final int EMPTY = 0;
    public static final int WHITE_MAN = 1;
    public static final int WHITE_KING = 2;
    public static final int BLACK_MAN = 3;
    public static final int BLACK_KING = 4;

    /** Flat 8x8 board, index = row*8 + col. */
    private final int[] board;

    /** True when it is White's turn to move. White starts. */
    private boolean whiteTurn;

    /*@ public normal_behavior
      @   ensures isWhiteTurn();
      @   assignable this.board, this.whiteTurn;
      @*/
    public CheckersRules() {
        this.board = new int[64];
        reset();
    }

    /*@ public normal_behavior
      @   ensures isWhiteTurn();
      @   assignable whiteTurn, board[*];
      @*/
    public void reset() {
        for (int i = 0; i < 64; i++) {
            int r = i / 8;
            int c = i % 8;
            if ((r + c) % 2 == 1) {          // playable (dark) squares only
                if (r < 3) {
                    board[i] = BLACK_MAN;
                } else if (r > 4) {
                    board[i] = WHITE_MAN;
                } else {
                    board[i] = EMPTY;
                }
            } else {
                board[i] = EMPTY;
            }
        }
        whiteTurn = true;
    }

    // ----------------------------------------------------------------- queries

    /*@ public normal_behavior
      @   ensures \result <==> (0 <= r && r < 8 && 0 <= c && c < 8);
      @   assignable \nothing;
      @*/
    public static /*@ pure @*/ boolean inBounds(int r, int c) {
        return 0 <= r && r < 8 && 0 <= c && c < 8;
    }

    /*@ public normal_behavior
      @   ensures \result == r * 8 + c;
      @   assignable \nothing;
      @*/
    public static /*@ pure @*/ int index(int r, int c) {
        return r * 8 + c;
    }

    /*@ public normal_behavior
      @   requires 0 <= r && r < 8 && 0 <= c && c < 8;
      @   ensures \result == board[r * 8 + c];
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ int pieceAt(int r, int c) {
        return board[r * 8 + c];
    }

    /*@ public normal_behavior
      @   ensures \result <==> (p == WHITE_MAN || p == WHITE_KING);
      @   assignable \nothing;
      @*/
    public static /*@ pure @*/ boolean isWhite(int p) {
        return p == WHITE_MAN || p == WHITE_KING;
    }

    /*@ public normal_behavior
      @   ensures \result <==> (p == BLACK_MAN || p == BLACK_KING);
      @   assignable \nothing;
      @*/
    public static /*@ pure @*/ boolean isBlack(int p) {
        return p == BLACK_MAN || p == BLACK_KING;
    }

    /*@ public normal_behavior
      @   ensures \result <==> (p == WHITE_KING || p == BLACK_KING);
      @   assignable \nothing;
      @*/
    public static /*@ pure @*/ boolean isKing(int p) {
        return p == WHITE_KING || p == BLACK_KING;
    }

    /*@ public normal_behavior
      @   ensures \result <==> ((white && isWhite(p)) || (!white && isBlack(p)));
      @   assignable \nothing;
      @*/
    public static /*@ pure @*/ boolean belongsTo(int p, boolean white) {
        return white ? isWhite(p) : isBlack(p);
    }

    /*@ public normal_behavior
      @   ensures \result == whiteTurn;
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean isWhiteTurn() {
        return whiteTurn;
    }

    /*@ public normal_behavior
      @   ensures 0 <= \result && \result <= 64;
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ int countPieces(boolean white) {
        int count = 0;
        for (int i = 0; i < 64; i++) {
            if (belongsTo(board[i], white)) {
                count++;
            }
        }
        return count;
    }

    // ---------------------------------------------------------- move geometry

    /** Absolute value of {@code x}; a tiny helper so the file stays import-free. */
    /*@ private normal_behavior
      @   ensures \result == (x < 0 ? -x : x);
      @   assignable \nothing;
      @*/
    private static /*@ pure @*/ int abs(int x) {
        return x < 0 ? -x : x;
    }

    /** Is forward row movement {@code dr} legal for piece value {@code p}? */
    /*@ private normal_behavior
      @   assignable \nothing;
      @*/
    private static /*@ pure @*/ boolean forwardOk(int p, int dr) {
        if (isKing(p)) {
            return true;
        }
        if (p == WHITE_MAN) {
            return dr < 0;
        }
        if (p == BLACK_MAN) {
            return dr > 0;
        }
        return false;
    }

    /**
     * Legal non-capturing step (fr,fc)->(tr,tc) for the given side. A man moves
     * exactly one square diagonally forward; a flying king slides any distance
     * along a clear diagonal.
     */
    /*@ public normal_behavior
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean isSimpleStepFor(boolean white, int fr, int fc, int tr, int tc) {
        if (!inBounds(fr, fc) || !inBounds(tr, tc)) {
            return false;
        }
        int p = board[fr * 8 + fc];
        if (!belongsTo(p, white)) {
            return false;
        }
        if (board[tr * 8 + tc] != EMPTY) {
            return false;
        }
        int dr = tr - fr;
        int dc = tc - fc;
        if (dr == 0 || abs(dr) != abs(dc)) {     // must be a real diagonal
            return false;
        }
        int sr = dr > 0 ? 1 : -1;
        int sc = dc > 0 ? 1 : -1;
        int steps = abs(dr);
        if (!isKing(p)) {                        // man: single forward step
            return steps == 1 && forwardOk(p, dr);
        }
        // king: every square strictly between from and to must be empty
        int r = fr + sr;
        int c = fc + sc;
        for (int k = 1; k < steps; k++) {
            if (board[r * 8 + c] != EMPTY) {
                return false;
            }
            r += sr;
            c += sc;
        }
        return true;
    }

    /**
     * Legal capturing jump (fr,fc)->(tr,tc) for the given side. A man jumps an
     * adjacent enemy in any diagonal direction (distance 2). A flying king jumps
     * a single distant enemy — with only empty squares in between — and may land
     * on any empty square beyond it along the same diagonal.
     */
    /*@ public normal_behavior
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean isCaptureStepFor(boolean white, int fr, int fc, int tr, int tc) {
        if (!inBounds(fr, fc) || !inBounds(tr, tc)) {
            return false;
        }
        int p = board[fr * 8 + fc];
        if (!belongsTo(p, white)) {
            return false;
        }
        if (board[tr * 8 + tc] != EMPTY) {
            return false;
        }
        int dr = tr - fr;
        int dc = tc - fc;
        if (dr == 0 || abs(dr) != abs(dc)) {     // must be a real diagonal
            return false;
        }
        int sr = dr > 0 ? 1 : -1;
        int sc = dc > 0 ? 1 : -1;
        int steps = abs(dr);
        if (!isKing(p)) {                        // man: jump an adjacent enemy
            if (steps != 2) {
                return false;
            }
            int mid = board[(fr + sr) * 8 + (fc + sc)];
            return belongsTo(mid, !white);
        }
        // king: exactly one enemy strictly between from and to, nothing else
        int enemies = 0;
        int r = fr + sr;
        int c = fc + sc;
        for (int k = 1; k < steps; k++) {
            int q = board[r * 8 + c];
            if (q != EMPTY) {
                if (belongsTo(q, white)) {
                    return false;                // own piece blocks the line
                }
                enemies++;
            }
            r += sr;
            c += sc;
        }
        return enemies == 1;
    }

    /**
     * Can the given side's piece on (r,c) capture, scanning one diagonal
     * direction {@code (sr,sc)}? Handles both the man's adjacent jump and the
     * flying king's distant jump.
     */
    /*@ private normal_behavior
      @   assignable \nothing;
      @*/
    private /*@ pure @*/ boolean canCaptureDir(boolean white, int r, int c, int sr, int sc) {
        int p = board[r * 8 + c];
        if (!belongsTo(p, white)) {
            return false;
        }
        if (!isKing(p)) {                        // man: adjacent enemy, empty beyond
            int mr = r + sr;
            int mc = c + sc;
            int lr = r + 2 * sr;
            int lc = c + 2 * sc;
            if (!inBounds(lr, lc)) {
                return false;
            }
            if (board[lr * 8 + lc] != EMPTY) {
                return false;
            }
            return belongsTo(board[mr * 8 + mc], !white);
        }
        // king: find the first non-empty square; it must be an enemy with an
        // empty square immediately beyond it (somewhere to land).
        int rr = r + sr;
        int cc = c + sc;
        for (int k = 1; inBounds(rr, cc); k++) {
            int q = board[rr * 8 + cc];
            if (q != EMPTY) {
                if (belongsTo(q, white)) {
                    return false;                // own piece blocks the line
                }
                int br = rr + sr;
                int bc = cc + sc;
                return inBounds(br, bc) && board[br * 8 + bc] == EMPTY;
            }
            rr += sr;
            cc += sc;
        }
        return false;
    }

    /** Can the given side's piece on (r,c) capture in any diagonal direction? */
    /*@ public normal_behavior
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean canCaptureFor(boolean white, int r, int c) {
        return canCaptureDir(white, r, c, -1, -1)
            || canCaptureDir(white, r, c, -1, 1)
            || canCaptureDir(white, r, c, 1, -1)
            || canCaptureDir(white, r, c, 1, 1);
    }

    /** Does the given side have any capture available anywhere? */
    /*@ public normal_behavior
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean sideHasCapture(boolean white) {
        for (int i = 0; i < 64; i++) {
            if (belongsTo(board[i], white) && canCaptureFor(white, i / 8, i % 8)) {
                return true;
            }
        }
        return false;
    }

    /*@ public normal_behavior
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean sideHasMove(boolean white) {
        for (int i = 0; i < 64; i++) {
            if (!belongsTo(board[i], white)) {
                continue;
            }
            int r = i / 8;
            int c = i % 8;
            // A piece that can move at all can move to an adjacent empty square
            // (a flying king only moves further when the adjacent square is
            // free), so the four one-step probes detect any mobility.
            if (canCaptureFor(white, r, c)
                || isSimpleStepFor(white, r, c, r - 1, c - 1)
                || isSimpleStepFor(white, r, c, r - 1, c + 1)
                || isSimpleStepFor(white, r, c, r + 1, c - 1)
                || isSimpleStepFor(white, r, c, r + 1, c + 1)) {
                return true;
            }
        }
        return false;
    }

    // ---- convenience wrappers bound to the side to move (used by the UI) ----

    /*@ public normal_behavior
      @   ensures \result == isSimpleStepFor(isWhiteTurn(), fr, fc, tr, tc);
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean isSimpleStep(int fr, int fc, int tr, int tc) {
        return isSimpleStepFor(whiteTurn, fr, fc, tr, tc);
    }

    /*@ public normal_behavior
      @   ensures \result == isCaptureStepFor(isWhiteTurn(), fr, fc, tr, tc);
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean isCaptureStep(int fr, int fc, int tr, int tc) {
        return isCaptureStepFor(whiteTurn, fr, fc, tr, tc);
    }

    /*@ public normal_behavior
      @   ensures \result == canCaptureFor(isWhiteTurn(), r, c);
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean canCapture(int r, int c) {
        return canCaptureFor(whiteTurn, r, c);
    }

    /**
     * Full legality of (fr,fc)->(tr,tc) for the side to move, honouring the
     * mandatory-capture rule: if any capture exists, only captures are legal.
     */
    /*@ public normal_behavior
      @   assignable \nothing;
      @*/
    public /*@ pure @*/ boolean isLegalMove(int fr, int fc, int tr, int tc) {
        if (!inBounds(fr, fc)) {
            return false;
        }
        if (!belongsTo(board[fr * 8 + fc], whiteTurn)) {
            return false;
        }
        if (sideHasCapture(whiteTurn)) {
            return isCaptureStepFor(whiteTurn, fr, fc, tr, tc);
        }
        return isSimpleStepFor(whiteTurn, fr, fc, tr, tc)
            || isCaptureStepFor(whiteTurn, fr, fc, tr, tc);
    }

    // --------------------------------------------------------------- mutation

    /**
     * Applies a move assumed legal (call {@link #isLegalMove} first). Handles the
     * capture removal, promotion, and multi-jump chaining. For a flying king the
     * single captured piece is found and removed anywhere along the travelled
     * diagonal.
     *
     * @return {@code true} if the same piece must keep jumping (turn unchanged);
     *         {@code false} if the move is complete and the turn has rotated.
     */
    /*@ public normal_behavior
      @   requires isLegalMove(fr, fc, tr, tc);
      @   assignable board[*], whiteTurn;
      @*/
    public boolean applyMove(int fr, int fc, int tr, int tc) {
        boolean capture = isCaptureStepFor(whiteTurn, fr, fc, tr, tc);
        int from = fr * 8 + fc;
        int to = tr * 8 + tc;
        int p = board[from];

        board[to] = p;
        board[from] = EMPTY;
        if (capture) {
            // Clear every square strictly between from and to; exactly one of
            // them holds the captured enemy (guaranteed by isCaptureStepFor).
            int sr = tr > fr ? 1 : -1;
            int sc = tc > fc ? 1 : -1;
            int r = fr + sr;
            int c = fc + sc;
            while (r != tr || c != tc) {
                board[r * 8 + c] = EMPTY;
                r += sr;
                c += sc;
            }
        }

        boolean promoted = false;
        if (p == WHITE_MAN && tr == 0) {
            board[to] = WHITE_KING;
            promoted = true;
        } else if (p == BLACK_MAN && tr == 7) {
            board[to] = BLACK_KING;
            promoted = true;
        }

        // A man that promotes mid-capture keeps jumping as a king, so the
        // continuation is checked against the piece now standing on (tr,tc).
        boolean mustContinue = capture && canCaptureFor(whiteTurn, tr, tc);
        if (!mustContinue) {
            whiteTurn = !whiteTurn;
        }
        return mustContinue;
    }

    /*@ public normal_behavior
      @   ensures \result == 0 || \result == 1 || \result == 2;
      @   assignable \nothing;
      @*/
    public int winner() {
        if (countPieces(true) == 0) {
            return 2;
        }
        if (countPieces(false) == 0) {
            return 1;
        }
        if (!sideHasMove(whiteTurn)) {
            return whiteTurn ? 2 : 1;        // side to move is stuck
        }
        return 0;
    }
}
