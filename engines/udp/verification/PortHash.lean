import FictionetEngineUdp
import Entropy
import Table

/-! # RFC 6056 section 3.3.3's `F()` returns

The engine's port-0 bind computes `F(local, remote, remote port, key)` with
core's `port_hash` over ChaCha20 (`fictionet_core::endpoints::port_hash`).
Its value is any number to the bind's spec (any free port of the range is
allowed), so the proofs need only that the call returns, for every key and
every pair of addresses: each write lands inside the 40-octet message, each
shift is narrower than its word, and ChaCha20's block returns
(`EntropyProofs.chacha20_block_spec`).
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_core.net.header

namespace UdpPortHash

theorem put_address_loop0_spec (out : Array U8 40#usize) (at' : Usize) (a : U32) (i : Usize)
    (hat : at'.val + 5 ≤ 40) (hi : i.val ≤ 4) :
    endpoints.put_address_loop0 out at' a i ⦃ _ => True ⦄ := by
  unfold endpoints.put_address_loop0
  apply loop.spec_decr_nat (fun p => 4 - p.2.val) (fun p => p.2.val ≤ 4)
  · rintro ⟨o, j⟩ hj
    dsimp only at hj
    simp only [endpoints.put_address_loop0.body, lift, bind_ok]
    split
    · step*
    · simp only [WP.spec_ok]
  · exact hi

theorem put_address_loop1_spec (out : Array U8 40#usize) (at' : Usize) (a : U128) (i : Usize)
    (hat : at'.val + 17 ≤ 40) (hi : i.val ≤ 16) :
    endpoints.put_address_loop1 out at' a i ⦃ _ => True ⦄ := by
  unfold endpoints.put_address_loop1
  apply loop.spec_decr_nat (fun p => 16 - p.2.val) (fun p => p.2.val ≤ 16)
  · rintro ⟨o, j⟩ hj
    dsimp only at hj
    simp only [endpoints.put_address_loop1.body, lift, bind_ok]
    split
    · step*
    · simp only [WP.spec_ok]
  · exact hi

/-- An address at `at'` with room for the longest one: the position after it
is at most `at' + 17`. -/
theorem put_address_spec (out : Array U8 40#usize) (at' : Usize) (address : Address)
    (hat : at'.val + 17 ≤ 40) :
    endpoints.put_address out at' address ⦃ r => r.1.val ≤ at'.val + 17 ⦄ := by
  unfold endpoints.put_address
  cases address with
  | V4 a =>
    obtain ⟨o1, h1, -⟩ := TableProofs.ok_of_spec (Array.update_spec out at' 4#u8 (by simp; omega))
    obtain ⟨o2, h2, -⟩ := TableProofs.ok_of_spec
      (put_address_loop0_spec o1 at' a 0#usize (by omega) (by simp))
    obtain ⟨i, hi, vi⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at') (y := 5#usize)
      (by scalar_tac))
    simp only [h1, h2, hi, bind_ok, WP.spec_ok]
    simp only [show (5#usize).val = 5 from rfl] at vi
    omega
  | V6 a =>
    obtain ⟨o1, h1, -⟩ := TableProofs.ok_of_spec (Array.update_spec out at' 16#u8 (by simp; omega))
    obtain ⟨o2, h2, -⟩ := TableProofs.ok_of_spec
      (put_address_loop1_spec o1 at' a 0#usize (by omega) (by simp))
    obtain ⟨i, hi, vi⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at') (y := 17#usize)
      (by scalar_tac))
    simp only [h1, h2, hi, bind_ok, WP.spec_ok]
    simp only [show (17#usize).val = 17 from rfl] at vi
    omega

theorem put_port_spec (out : Array U8 40#usize) (at' : Usize) (port : U16)
    (hat : at'.val + 2 ≤ 40) :
    endpoints.put_port out at' port ⦃ r => r.1.val = at'.val + 2 ⦄ := by
  unfold endpoints.put_port
  simp only [lift, bind_ok]
  step*

theorem first_word_spec (bytes : Array U8 32#usize) :
    endpoints.first_word bytes ⦃ _ => True ⦄ := by
  unfold endpoints.first_word
  simp only [lift, bind_ok]
  step*

theorem prf_loop0_spec (length : Usize) (padded : Array U8 48#usize) (octet : Usize)
    (hi : octet.val ≤ 8) :
    endpoints.prf_loop0 length padded octet ⦃ _ => True ⦄ := by
  unfold endpoints.prf_loop0
  apply loop.spec_decr_nat (fun p => 8 - p.2.val) (fun p => p.2.val ≤ 8)
  · rintro ⟨o, j⟩ hj
    dsimp only at hj
    simp only [endpoints.prf_loop0.body, lift, bind_ok]
    split
    · step*
    · simp only [WP.spec_ok]
  · exact hi

theorem prf_loop1_spec (message : Slice U8) (length : Usize) (padded : Array U8 48#usize)
    (at' : Usize) (hl : length.val ≤ message.val.length) (h40 : length.val ≤ 40)
    (hi : at'.val ≤ length.val) :
    endpoints.prf_loop1 message length padded at' ⦃ _ => True ⦄ := by
  unfold endpoints.prf_loop1
  apply loop.spec_decr_nat (fun p => length.val - p.2.val) (fun p => p.2.val ≤ length.val)
  · rintro ⟨o, j⟩ hj
    dsimp only at hj
    simp only [endpoints.prf_loop1.body]
    split
    · step*
    · simp only [WP.spec_ok]
  · exact hi

theorem prf_loop2_loop0_spec (padded : Array U8 48#usize) (done1 : Usize) (word : U64)
    (shift : Usize) (hd : done1.val ≤ 5) (hi : shift.val ≤ 8) :
    endpoints.prf_loop2_loop0 padded done1 word shift ⦃ _ => True ⦄ := by
  unfold endpoints.prf_loop2_loop0
  apply loop.spec_decr_nat (fun p => 8 - p.2.val) (fun p => p.2.val ≤ 8)
  · rintro ⟨w, j⟩ hj
    dsimp only at hj
    simp only [endpoints.prf_loop2_loop0.body, lift, bind_ok]
    split
    · step*
    · simp only [WP.spec_ok]
  · exact hi

theorem prf_loop2_loop1_spec (state : Array U8 32#usize) (block : Array U8 64#usize)
    (copied : Usize) (hi : copied.val ≤ 32) :
    endpoints.prf_loop2_loop1 state block copied ⦃ _ => True ⦄ := by
  unfold endpoints.prf_loop2_loop1
  apply loop.spec_decr_nat (fun p => 32 - p.2.val) (fun p => p.2.val ≤ 32)
  · rintro ⟨o, j⟩ hj
    dsimp only at hj
    simp only [endpoints.prf_loop2_loop1.body]
    split
    · step*
    · simp only [WP.spec_ok]
  · exact hi

theorem prf_loop2_spec (padded : Array U8 48#usize) (words : Usize)
    (state : Array U8 32#usize) (done1 : Usize) (hw : words.val ≤ 6) (hi : done1.val ≤ words.val) :
    endpoints.prf_loop2 entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () padded words
      state done1 ⦃ _ => True ⦄ := by
  unfold endpoints.prf_loop2
  apply loop.spec_decr_nat (fun p => words.val - p.2.val) (fun p => p.2.val ≤ words.val)
  · rintro ⟨st, j⟩ hj
    dsimp only at hj
    simp only [endpoints.prf_loop2.body]
    split
    · rename_i hlt
      have hj5 : j.val ≤ 5 := by scalar_tac
      obtain ⟨word, hword, -⟩ := TableProofs.ok_of_spec
        (prf_loop2_loop0_spec padded j 0#u64 0#usize hj5 (by simp))
      obtain ⟨block, hblock, -⟩ := EntropyProofs.chacha20_block_spec st word
      obtain ⟨st', hst', -⟩ := TableProofs.ok_of_spec (prf_loop2_loop1_spec st block 0#usize (by simp))
      simp only [hword, hblock, hst', bind_ok]
      step*
    · simp only [WP.spec_ok]
  · exact hi

theorem prf_spec (key : Array U8 32#usize) (message : Slice U8) :
    endpoints.prf entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () key message
      ⦃ _ => True ⦄ := by
  unfold endpoints.prf
  obtain ⟨length, hlen, hlv⟩ : ∃ length : Usize,
      (if Slice.len message < endpoints.PRF_MESSAGE then ok (Slice.len message)
        else ok endpoints.PRF_MESSAGE : Result Usize) = ok length ∧
      length.val ≤ message.val.length ∧ length.val ≤ 40 := by
    split
    · rename_i h
      refine ⟨_, rfl, by simp, ?_⟩
      have : (Slice.len message).val < endpoints.PRF_MESSAGE.val := by scalar_tac
      simp [endpoints.PRF_MESSAGE] at this ⊢
      omega
    · rename_i h
      refine ⟨_, rfl, ?_, by simp [endpoints.PRF_MESSAGE]⟩
      have : ¬ (Slice.len message).val < endpoints.PRF_MESSAGE.val := by scalar_tac
      simp [endpoints.PRF_MESSAGE] at this ⊢
      omega
  simp only [hlen, bind_ok]
  obtain ⟨p1, hp1, -⟩ := TableProofs.ok_of_spec
    (prf_loop0_spec length (Array.repeat 48#usize 0#u8) 0#usize (by simp))
  obtain ⟨p2, hp2, -⟩ := TableProofs.ok_of_spec
    (prf_loop1_spec message length p1 0#usize hlv.1 hlv.2 (by simp))
  simp only [hp1, hp2, bind_ok]
  obtain ⟨i1, hi1, vi1⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := 8#usize) (y := length)
    (by scalar_tac))
  obtain ⟨words, hwords, vw⟩ := TableProofs.ok_of_spec
    (core.num.Usize.div_ceil.spec_bounds i1 8#usize (by simp))
  simp only [hi1, hwords, bind_ok]
  have h6 : words.val ≤ 6 := by
    simp only [show (8#usize).val = 8 from rfl] at vi1 vw
    omega
  exact prf_loop2_spec p2 words key 0#usize h6 (by simp)

/-- `port_hash` over ChaCha20 returns, for every key, pair of addresses and
remote port. -/
theorem port_hash_ok (key : Array U8 32#usize) (loc remote : Address) (port : U16) :
    ∃ v, endpoints.port_hash entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () key loc
      remote port = ok v := by
  unfold endpoints.port_hash
  obtain ⟨⟨at1, m1⟩, h1, v1⟩ := TableProofs.ok_of_spec
    (put_address_spec (Array.repeat 40#usize 0#u8) 0#usize loc (by simp))
  obtain ⟨⟨at2, m2⟩, h2, v2⟩ := TableProofs.ok_of_spec
    (put_address_spec m1 at1 remote (by simp at v1; omega))
  obtain ⟨⟨at3, m3⟩, h3, v3⟩ := TableProofs.ok_of_spec
    (put_port_spec m2 at2 port (by simp at v1 v2; omega))
  simp only at v1 v2 v3
  have hle : at3.val ≤ 40 := by simp at v1; omega
  obtain ⟨s, hs, -⟩ := TableProofs.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := at3 } m3.to_slice
      (by simp; scalar_tac))
  obtain ⟨a, ha, -⟩ := TableProofs.ok_of_spec (prf_spec key s)
  obtain ⟨v, hv, -⟩ := TableProofs.ok_of_spec (first_word_spec a)
  exact ⟨v, by simp [h1, h2, h3, Array.index_SliceIndexRangeToUsizeSlice, hs, ha, hv]⟩
