package ua.nure.fmviv.logic;

public class GiveawaysRules extends CheckersRules {

    @Override
    public /*@ pure @*/ int winner() {
        var checkersWinner = super.winner();

        if (checkersWinner == 1)
            return 2;
        else if (checkersWinner == 2)
            return 1;
        else
            return 0;
    }
}
