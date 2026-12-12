package ua.nure.fmviv;

/**
 * Desktop entry point: launches the full KeY graphical user interface.
 *
 * <p>KeY's own GUI lives in {@code de.uka.ilkd.key.core.Main}. Delegating to it
 * gives you the complete interactive prover window, into which you can load the
 * example Java files from the {@code examples/} folder and verify them by hand.
 *
 * <p>Run with:
 * <pre>
 *   mvn compile exec:java
 * </pre>
 * or, after {@code mvn package}:
 * <pre>
 *   java -jar target/Lab2-1.0-SNAPSHOT-app.jar
 * </pre>
 */
public final class KeyGuiApp {

    private KeyGuiApp() {
    }

    public static void main(String[] args) {
        // Any arguments are forwarded to KeY (e.g. a path to a .java/.key file to open).
        de.uka.ilkd.key.core.Main.main(args);
    }
}
