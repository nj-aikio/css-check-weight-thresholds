Bounded search for a weight-12 sharpness example

Result. No qualifying example appeared in the families tested below. The data
support neither a general exclusion at weight 12 nor a sharpness theorem.

Run from the deliverable directory with standard-library Python:

  python -B witness_search/screen_wjs.py
  python -B witness_search/test_sparse_spaces.py

The first script reads the seven matrices with published d_Z >= 4 among the 74
Pareto representatives. For each matrix it enumerates the whole X-stabilizer
space and adds independent words in order of increasing weight. The weight
where the rank first reaches the full rank is the least possible maximum row
weight over all presentations of that space. The results for indices
1, 2, 3, 4, 8, 17 and 47 are 26, 24, 26, 24, 24, 24 and 24, respectively.
Distances in this first screen are those published with the source matrices.

The second script takes each of the 74 matrices and forms S from all words
of weight at most 12 in its X-stabilizer space. Let D be the span of all
words of weight 1, 2 or 3 in the orthogonal complement of S. The condition
d_Z >= 4 requires V to lie inside the orthogonal complement of D. For 71
resulting spaces this already gives V = S. For the remaining three, set
W = (D + span{a*b: a,b in S})-perp, with * the coordinatewise product.
Full-support aligned triple orthogonality requires V to lie in W. On each
of the three spaces, the parity of the triple intersection vanishes for
every triple of basis vectors of W, and hence for all vectors of W. These
three checks address the full-support gate. Subset gates can have different
orthogonality equations. A separate test constructs six spaces from the two
vertex-incidence families on products of cycles of sizes (4,4), (4,6) and
(6,6), with and without diagonal half-turn identification. Three have V = S
from distance alone and the other three have zero triple form on W.

The frozen verify_qldpc_ccz.py, SHA-256
fdba51ec153e1eb9481e82a69e1e413cf9632d05fb58360044528086881c0ac5,
uses a mandatory maximum row weight of eight in verify() at line 333, for
all profiles. The full CLI therefore rejects an input with a weight-12 row
before checking its gate or distances. The sparse-space screen imports the
unchanged binary linear algebra routines from this verifier. There is no
positive candidate for a distance or gate certificate.

Data attribution. wjs_frontier.json is an unmodified copy of the public
pareto_frontier.json by Adam Wills, Shubham P. Jain and Shraddha Singh,
“Generalised triorthogonal protocols through length 54,” licensed CC BY 4.0.
The authors optimized length and space footprint at fixed output and distance.
Their frontier is not an exhaustive list of matrices at those lengths.

  Catalogue: https://github.com/AWillsQuantum/generalised_triorthogonal_classification/blob/main/data/protocols/pareto_frontier.json
  Archived data: https://doi.org/10.6084/m9.figshare.33717319
  Paper: https://arxiv.org/abs/2609.30860
  Licence: https://creativecommons.org/licenses/by/4.0/
  SHA-256: 2a6855bc82ff67c5c7f5d9730abf9d32ea1a28ee1f126a627e5d85d0bafa670f
