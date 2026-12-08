# Exact trajectories of cellular automaton 56528 on periodic rings

Lean 4 verifies a deterministic, all-time solution for the four-input binary
rule 56528 on every ring of positive size. This extends the
[earlier worst-case transient bound](https://github.com/student3336/ca56528-lean-proof):
instead of only bounding the number of steps, it computes each particle's
position and characterizes exactly when a given ring enters its eventual
cycle.

For a nonempty ring, lift the occupied sites to a strictly increasing
periodic sequence of integer positions p(i). Write g(i) = p(i+1) - p(i) - 1.
Call a gap at least 2 a barrier and a gap equal to 1 a unit gap. Define
F(i,t) as the number of unit gaps among g(i),...,g(i+t-1) strictly before
the first barrier in that interval. Then:

* At time t the lift of particle i is p(i) + F(i,t). A site is occupied
  exactly when it is the position of some particle. This directly predicts
  the binary evolution without iterating intermediate configurations.
* A barrier at i has size g(i) + F(i+1,t) at time t.
* If a barrier is present, the transient is the largest distance in gaps
  from an initial unit gap back to the previous barrier, or zero if there
  are no unit gaps. Equivalently, the system is on its eventual cycle at
  time t if and only if the preceding t gap slots of every initial unit gap
  contain a barrier. That cycle is then a fixed point. A nonempty ring
  without barriers is on a shift cycle from time zero; the empty ring is
  fixed.

The induction uses the fact that a unit gap observed at time t and index i
must have started at index i+t, with no initial barrier between the two.
Each such observation makes particle i move one site on the next tick.
Cumulatively this is exactly the initial prefix count F. The original
kernel-checked particle/bit equivalence lets the position formula and
cycle criterion apply to raw configurations, not just chosen gap strings.

## Lean results and reproduction

See Orbit.lean: `raw_orbit_formula`, `barrier_growth_formula`,
`onCycle_iff_window`, and `raw_onCycle_iff`. With the pinned toolchain
on PATH, run `bash verify.sh`. No Mathlib dependency. The script compiles
all modules with warnings as errors and checks the axioms of all headline
declarations. The independent `python3 diagnostic_orbit.py` comparison
exhausts every binary initial state for sizes 1 through 12. It is not a
dependency of the proof. BUILD-LOG.txt records the local verification;
a GitHub Actions configuration is provided, not independently run remotely.

## Source and scope

The rule and qualitative absorption mechanism are from
[Fukś and Jin, §§2–4](https://arxiv.org/html/2601.00479v1),
[IJMPC 31, 2050172](https://doi.org/10.1142/S0129183120501727).
The paper studies preimages, block probabilities, and local-structure
approximation, including exact probabilistic formulas for certain blocks;
these are not the deterministic particle trajectory identity here.
On 2026-12-03 UTC we checked the arXiv text, the publication record and
[author bibliography](https://lie.ac.brocku.ca/~hfuks/hfpub_bib.html),
and public GitHub searches using rule number, author names, exact finite-ring
trajectory/absorption, and Lean terms. The closest Lean match was the
earlier sharp worst-case proof linked above. No identical all-time
particle-position and per-ring transient formalization was located in that
search; this is not a priority claim. The broader infinite-lattice
local-structure conjecture and the distribution over all ring configurations
are not proved here.
