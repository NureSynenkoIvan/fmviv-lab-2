package ua.nure.fmviv;

import ua.nure.fmviv.logic.CheckersRules;

import javax.swing.JButton;
import javax.swing.JFrame;
import javax.swing.JLabel;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.SwingUtilities;
import javax.swing.border.EmptyBorder;
import java.awt.BorderLayout;
import java.awt.Color;
import java.awt.Dimension;
import java.awt.Font;
import java.awt.Graphics;
import java.awt.Graphics2D;
import java.awt.RenderingHints;
import java.awt.event.MouseAdapter;
import java.awt.event.MouseEvent;

/**
 * Swing desktop front-end for the checkers game. All rules live in
 * {@link CheckersRules}; this class only draws the board and translates clicks
 * into legal moves. Sides simply rotate: White moves, then Black, and so on —
 * there are no player profiles.
 *
 * <p>Run with {@code mvn compile exec:java} (this is the default main class) or,
 * after {@code mvn package}, {@code java -jar target/Lab2-1.0-SNAPSHOT-app.jar}.
 */
public final class CheckersApp {

    public static void main(String[] args) {
        SwingUtilities.invokeLater(() -> {
            JFrame frame = new JFrame("Checkers");
            frame.setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
            frame.setResizable(false);

            CheckersRules game = new CheckersRules();
            JLabel status = new JLabel();
            status.setFont(new Font("SansSerif", Font.BOLD, 16));
            status.setBorder(new EmptyBorder(8, 12, 8, 12));

            BoardPanel board = new BoardPanel(game, status);

            JButton newGame = new JButton("New Game");
            newGame.addActionListener(e -> board.newGame());
            JPanel south = new JPanel();
            south.add(newGame);

            frame.setLayout(new BorderLayout());
            frame.add(status, BorderLayout.NORTH);
            frame.add(board, BorderLayout.CENTER);
            frame.add(south, BorderLayout.SOUTH);
            frame.pack();
            frame.setLocationRelativeTo(null);
            frame.setVisible(true);
        });
    }

    /** The clickable 8x8 board. */
    private static final class BoardPanel extends JPanel {

        private static final int SQUARE = 72;
        private static final int BOARD_PX = SQUARE * 8;

        private static final Color LIGHT_SQ = new Color(0xEE, 0xEE, 0xD2);
        private static final Color DARK_SQ = new Color(0x76, 0x96, 0x56);
        private static final Color HILITE = new Color(0xF6, 0xF6, 0x69);
        private static final Color DOT = new Color(0x3A, 0x3A, 0x3A, 0xB0);
        private static final Color WHITE_FILL = new Color(0xF5, 0xF5, 0xF5);
        private static final Color WHITE_EDGE = new Color(0xB8, 0xB8, 0xB8);
        private static final Color BLACK_FILL = new Color(0x2B, 0x2B, 0x2B);
        private static final Color BLACK_EDGE = Color.BLACK;
        private static final Color KING_MARK = new Color(0xD4, 0xAF, 0x37);

        private final CheckersRules game;
        private final JLabel status;

        private int selR = -1;          // selected piece, or -1/-1 if none
        private int selC = -1;
        private boolean locked = false; // mid multi-jump: selection is forced

        BoardPanel(CheckersRules game, JLabel status) {
            this.game = game;
            this.status = status;
            setPreferredSize(new Dimension(BOARD_PX, BOARD_PX));
            addMouseListener(new MouseAdapter() {
                @Override
                public void mousePressed(MouseEvent e) {
                    onClick(e.getX(), e.getY());
                }
            });
            updateStatus();
        }

        void newGame() {
            game.reset();
            selR = selC = -1;
            locked = false;
            updateStatus();
            repaint();
        }

        private boolean hasSelection() {
            return selR >= 0 && selC >= 0;
        }

        private void onClick(int px, int py) {
            if (game.winner() != 0) {
                return;
            }
            int c = px / SQUARE;
            int r = py / SQUARE;
            if (!CheckersRules.inBounds(r, c)) {
                return;
            }

            // Click on a legal destination for the selected piece -> move.
            if (hasSelection() && game.isLegalMove(selR, selC, r, c)) {
                boolean mustContinue = game.applyMove(selR, selC, r, c);
                if (mustContinue) {
                    selR = r;               // same piece keeps jumping
                    selC = c;
                    locked = true;
                } else {
                    selR = selC = -1;
                    locked = false;
                }
                updateStatus();
                repaint();
                announceIfOver();
                return;
            }

            // Otherwise (re)select one of the current side's pieces.
            if (!locked) {
                int p = game.pieceAt(r, c);
                if (p != CheckersRules.EMPTY
                        && CheckersRules.belongsTo(p, game.isWhiteTurn())) {
                    selR = r;
                    selC = c;
                    repaint();
                    return;
                }
                selR = selC = -1;
                repaint();
            }
        }

        private void announceIfOver() {
            int w = game.winner();
            if (w != 0) {
                String name = (w == 1) ? "White" : "Black";
                SwingUtilities.invokeLater(() ->
                        JOptionPane.showMessageDialog(this, name + " wins!",
                                "Game over", JOptionPane.INFORMATION_MESSAGE));
            }
        }

        private void updateStatus() {
            int w = game.winner();
            if (w != 0) {
                String name = (w == 1) ? "White" : "Black";
                status.setForeground(new Color(0x8B, 0x00, 0x00));
                status.setText(name + " wins!  —  press \"New Game\" to play again.");
                return;
            }
            String name = game.isWhiteTurn() ? "White" : "Black";
            status.setForeground(Color.DARK_GRAY);
            status.setText(name + " to move" + (locked ? "  (must continue jumping)" : ""));
        }

        @Override
        protected void paintComponent(Graphics g0) {
            super.paintComponent(g0);
            Graphics2D g = (Graphics2D) g0;
            g.setRenderingHint(RenderingHints.KEY_ANTIALIASING,
                    RenderingHints.VALUE_ANTIALIAS_ON);

            // squares
            for (int r = 0; r < 8; r++) {
                for (int c = 0; c < 8; c++) {
                    Color base = ((r + c) % 2 == 0) ? LIGHT_SQ : DARK_SQ;
                    if (selR == r && selC == c) {
                        base = HILITE;
                    }
                    g.setColor(base);
                    g.fillRect(c * SQUARE, r * SQUARE, SQUARE, SQUARE);
                }
            }

            // legal-destination dots for the selected piece
            if (hasSelection()) {
                g.setColor(DOT);
                for (int r = 0; r < 8; r++) {
                    for (int c = 0; c < 8; c++) {
                        if (game.isLegalMove(selR, selC, r, c)) {
                            int cx = c * SQUARE + SQUARE / 2;
                            int cy = r * SQUARE + SQUARE / 2;
                            g.fillOval(cx - 10, cy - 10, 20, 20);
                        }
                    }
                }
            }

            // pieces
            for (int r = 0; r < 8; r++) {
                for (int c = 0; c < 8; c++) {
                    int p = game.pieceAt(r, c);
                    if (p != CheckersRules.EMPTY) {
                        drawPiece(g, r, c, p);
                    }
                }
            }
        }

        private void drawPiece(Graphics2D g, int r, int c, int p) {
            boolean white = CheckersRules.isWhite(p);
            int cx = c * SQUARE + SQUARE / 2;
            int cy = r * SQUARE + SQUARE / 2;
            int rad = SQUARE / 2 - 8;

            g.setColor(white ? WHITE_FILL : BLACK_FILL);
            g.fillOval(cx - rad, cy - rad, rad * 2, rad * 2);
            g.setColor(white ? WHITE_EDGE : BLACK_EDGE);
            g.drawOval(cx - rad, cy - rad, rad * 2, rad * 2);
            g.drawOval(cx - rad + 1, cy - rad + 1, rad * 2 - 2, rad * 2 - 2);

            if (CheckersRules.isKing(p)) {
                g.setColor(KING_MARK);
                g.setFont(new Font("SansSerif", Font.BOLD, 30));
                String crown = "K";
                int w = g.getFontMetrics().stringWidth(crown);
                int h = g.getFontMetrics().getAscent();
                g.drawString(crown, cx - w / 2, cy + h / 2 - 2);
            }
        }
    }

    private CheckersApp() {
    }
}
