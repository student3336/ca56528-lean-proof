# Sharp worst-case transient for cellular automaton 56528

For every binary periodic ring of size N ≥ 1, the least uniform time by
which the trajectory has entered its eventual cycle is **max(0, N−4)**.
At fixed particle count P and hole count H = N−P it is **P−1** if P ≥ 2
and H ≥ 3, and **0** otherwise. Here a fixed point is a cycle of period 1.

The starting point is Fukś and Jin's [rule and finite-ring illustration](https://arxiv.org/html/2601.00479v1),
in particular equation (3), Proposition 2, and Figure 1. They describe
absorption of isolated holes by clusters, and prove results about block
probabilities. The finite-ring sharp bound proved here is distinct from
their broader infinite-lattice local-structure conjecture. A scoped
December 2, 2026 search of arXiv, scholarly records and publisher data,
and public GitHub indexes did not locate a statement/proof of the same
sharp finite-ring transient. This does not establish priority.

## Verify

Use Lean 4.19.0 (pinned in `lean-toolchain`); only the standard library is
required. Run `bash verify.sh` in the repository root. The script compiles
all modules in an empty temporary directory and checks axiom dependencies.
The optional Python diagnostic independently advances the bit rule on all
16,382 binary states of sizes 1–13. It is not an input to the Lean proof.
The included GitHub Actions workflow was not run in a remote repository.

## Formal statements

- `CA56528.motion_bits` proves that rightward particle motion at a
  single-hole gap implements the integer-coded local bit rule 56528.
- `CA56528.sharp_all_rings` quantifies over **all** N-periodic binary
  configurations and includes a matching worst-case witness.
- `CA56528.density_upper_raw` takes the actual count of ones in one
  period of an arbitrary configuration.
- `CA56528.density_sharp_raw` constructs a configuration with the exact
  requested positive particle/hole counts in the nontrivial case.
- `CA56528.one_at` gives the exact time-indexed fate of unit gaps.

The proof represents an arbitrary nonempty ring by the increasing
bi-infinite sequence obtained from the filtered list of occupied sites
in one period. Lean verifies both the representation and its step
correspondence to the original bit rule; the all-zero state is handled
separately. Thus the global result is not conditional on a gap model
assumption for the bit configurations.

## Proof sketch

Write g(i) for the number of holes from particle i to its successor, and
u(x) for the indicator of x=1. Over one step, particle i moves right by
u(g(i)), so the gap update is g'(i) = g(i)−u(g(i))+u(g(i+1)).
An initial gap of at least 2 stays at least 2. A unit gap at time t and
index i exists exactly if the original gaps at i through i+t−1 were
less than 2 and the original gap at i+t was 1. With at least one
barrier, a segment can contain at most P−1 ordinary gaps, so all unit
gaps disappear by time P−1. The bit state is fixed precisely when
there is no unit gap. The starting pattern with cyclic gaps
[H−1, 0, …, 0, 1] retains a unit gap at each earlier time when P≥2 and
H≥3. Since it eventually reaches a fixed point, it cannot be on a
nontrivial cycle at any earlier time.

Without a barrier, the entire state translates left at each step, so
it is already periodic. With a barrier and a unit gap, there must be
at least three holes total, and the particle-based bound is at most
N−4. Taking exactly three holes attains that bound wherever it is
positive.
