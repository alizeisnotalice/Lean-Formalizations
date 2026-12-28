# Exact finite calculation certificates
Companion to the public preprint [Sidon constants of four integer frequencies, version 1](https://hexagonmath.org/2612.08498v1), mathematical source SHA-256 cd53cce8523411c9b27c6e50dff689bdf463bdc890a63abd2ce73830e8b868aa.

The archived program and rational input files are retained byte-for-byte. Verify their SHA-256 manifest, then run the exact standard-library checks:

    python3 -B verify_replay.py

The program checks finite exceptional spectra (screen.py), algebraic cubic identities and outward-rounded rational intervals (quartic.py), exact rational atom vertices and recursive angular cell covers (angles.py, vertices.json), rational Sturm certificates for the two sign witnesses (separation.py), and the integer regression comparison (proof_audit.py). The replay result is replay.out. The last test intentionally prints a counterexample to an old, false auxiliary inequality; this is an expected negative regression, not a failure of the corrected manuscript argument. Its bounded tests do not establish the general totient theorem.

The optional exact_four.py symbolic-generation program (SymPy) and make_vertices.py atom-search program (NumPy/SciPy) are also preserved; they are not executed by the certificate verifier and no floating-point result is used as a certificate. If running a generator, do so on a separate copy to retain the checked rational input file. The general algebraic elimination procedure is theoretical, rather than a computation run for every diameter. These finite checks do not independently establish the infinite-dimensional, all-frequency, asymptotic or algebraic contact arguments.
