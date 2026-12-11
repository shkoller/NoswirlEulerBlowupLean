# Finite-time blowup for the axisymmetric Euler equations without swirl

This Lean 4 project formalizes the main theorem of [*Incompressible Euler Blowup Below the $C^{1,1/3}$ Threshold*](noswirl-euler-blowup-v4.pdf) for the prescribed datum of disjoint vortex rings in three space dimensions. The public theorem is [`EulerBlowup.finiteTimeBlowup`](EulerBlowup/Frozen/FiniteTimeBlowup.lean).

For each $0<\alpha<1/3$ and each admissible smooth cutoff, the theorem constructs an initial velocity $u_0\in C^{1,\alpha}(\mathbb R^3)\cap L^2(\mathbb R^3)$ with the prescribed compactly supported curl. The resulting classical solution has a finite maximal time $T>0$. If $\phi$ is its meridional flow map and $J(t)=\det D\phi(0,0,t)$, then $J(t)\to0$ as $t\uparrow T$. For every $0<\beta_0<(1-3\alpha)/32$ there is a constant $C>0$ such that

$$
0<J(t)^{\beta_0}\le 1-\tfrac12\beta_0 C t
\qquad (0\le t<T).
$$

The theorem rules out a classical extension agreeing with the solution on $[0,T)$. Its separate uniqueness conclusion compares classical velocities on their common interval when the competing velocity satisfies the time-integrated Euler equation against smooth, compactly supported divergence-free tests. The corollary for a strictly negative vorticity background is outside this release.

## Where to read the proof

| Mathematical object | Lean source |
| --- | --- |
| Initial scales, vorticity and labels | [Scales](EulerBlowup/Scales.lean) and [Datum](EulerBlowup/Datum.lean) |
| Concrete cutoff, Biot–Savart initial velocity, classical solution and maximality | [Cartesian](EulerBlowup/Cartesian.lean) |
| Determinant of the meridional flow map at the origin | [Axis](EulerBlowup/Axis.lean) |
| Clock estimates and the finite lifetime | [GeometricLifetime](EulerBlowup/GeometricLifetime.lean) |
| Local Euler existence and the uniqueness class | [PicardWellPosedness](EulerBlowup/PicardWellPosedness.lean) and [WeakEulerOverlap](EulerBlowup/WeakEulerOverlap.lean) |
| Assembly of the main theorem | [FiniteTimeBlowup](EulerBlowup/Internal/FiniteTimeBlowup.lean) |

The Cartesian coordinate and divergence conventions follow [OpenAI’s Euler solution definitions](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/SolutionDefinitions.lean). The definition of `velocityCurl` in `Cartesian.lean` adapts the cyclic-coordinate formula for `vorticity` from that file. Copyright 2026 The Formal Conjectures Authors. The upstream code is licensed under the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt).

## Reproduce the verification

Install [elan](https://lean-lang.org/install/) and Git. From the root of a fresh checkout run the following commands. The project selects Lean 4.29.1 and pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/5e932f97dd25535344f80f9dd8da3aab83df0fe6) and its dependencies in the [Lake manifest](lake-manifest.json).

```sh
export LEAN_NUM_THREADS=2
bash verification/cache.sh
lake build EulerBlowup
lake env lean verification/Check.lean
lake env leanchecker -v EulerBlowup
```

The [statement and axiom check](verification/Check.lean) checks the type of the main theorem, exhibits a smooth cutoff, and prints the theorem’s axioms. It also checks the transitive dependencies of declarations in the project modules and fails if it finds an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. An unfinished proof using `sorry` would introduce the disallowed axiom `sorryAx`. The last command replays the compiled project modules in Lean’s kernel.

For the result on a particular GitHub commit, open **Actions → Verify Lean** and select the run with that commit identifier. The [workflow](.github/workflows/verify.yml) runs the same build, axiom check and kernel replay.
