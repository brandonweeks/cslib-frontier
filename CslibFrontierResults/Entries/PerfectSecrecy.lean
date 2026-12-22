/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation

/-!
# Perfect secrecy and key equivocation for deterministic encryption
-/

register_result "perfect-secrecy-equal-cardinalities" where
  title := "Perfect secrecy with equally many keys, messages and ciphertexts"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Characterization of perfect systems with equal cardinalities",
      locator := "§10, p. 681" },
    { paper := StinsonPaterson2019, theorem := "Theorem 3.4",
      locator := "4th edition, §3.3, p. 68" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_ofPure_iff_of_card_eq]
  scope := "For finite K, M and C with |K| = |C| = |M|, any key PMF and deterministic encryption \
    that decryption inverts for every key, perfect secrecy holds exactly when the key is uniform \
    and each message goes to each ciphertext under exactly one key. Perfect secrecy quantifies \
    over every message PMF and every ciphertext of positive probability. M denotes Stinson and \
    Paterson's P. No adversary or computational bound."

register_result "deterministic-key-equivocation" where
  title := "Key equivocation equals joint input entropy minus ciphertext entropy"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Key equivocation formula following Theorem 7",
      locator := "§12, p. 687" },
    { paper := StinsonPaterson2019, theorem := "Theorem 3.10",
      locator := "4th edition, §3.5, p. 75" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.keyEquivocation_ofPure]
  scope := "For arbitrary independent PMFs on finite keys K and messages M, ofPure encrypts \
    deterministically to a finite C and decryption inverts encryption for every key. With \
    ciphertext first in the joint law, H(K | C) = H(K) + H(M) − H(C) in bits. C denotes \
    Shannon's E and M denotes Stinson and Paterson's P. No adversary or computational bound."
