import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.QueueOwed

/-! # `Tcp::queue_owed` on a lawful owed ring with room

`queue_owed` writes its item at the tail of the ring, slot
`(owed_start + owed_len) % cap`, counts one more entry and changes nothing
else on the host (`queue_owed_exact`). The facts are the ones the shared
stepper of a host event that appends an owed reply reads
(`step_host_reply_owe`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj sub_ok ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- `queue_owed` with room: the item at the tail, one more entry, every
other part of the host kept. -/
theorem queue_owed_exact (s : Tcp M Bf Rn Rw Ow) (item : Owed)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let cap := ((owedLaw laws).view s.owed).length
    let idx := (s.owed_start.val + s.owed_len.val) % cap
    ∃ s2, Tcp.queue_owed mem s item = ok (true, s2) ∧
      s2 = { s with owed := s2.owed, owed_len := s2.owed_len } ∧
      s2.owed_len.val = s.owed_len.val + 1 ∧
      ((owedLaw laws).view s2.owed).length = cap ∧
      ∀ j, j < cap →
        ((owedLaw laws).view s2.owed).val[j]? =
          if j = idx then some item else ((owedLaw laws).view s.owed).val[j]? := by
  set cap := ((owedLaw laws).view s.owed).length
  set idx := (s.owed_start.val + s.owed_len.val) % cap
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  obtain ⟨at_, hat, hatv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  have hat1_ex : ∃ at1 : Usize,
      TcpEffect.wrapAt at_ (Slice.len ((owedLaw laws).view s.owed)) = ok at1 ∧ at1.val = idx := by
    unfold TcpEffect.wrapAt
    by_cases hge : at_ ≥ Slice.len ((owedLaw laws).view s.owed)
    · have hgev : cap ≤ at_.val := by rw [← hlen_places]; exact hge
      obtain ⟨d, hd, _⟩ :=
        ok_of_spec (UScalar.sub_spec (x := at_) (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
      have hdv : d.val = at_.val - (Slice.len ((owedLaw laws).view s.owed)).val := (sub_ok _ _ d hd).2
      refine ⟨d, by simp only [hge, ↓reduceIte, hd], ?_⟩
      rw [hdv, hlen_places, hatv]
      have h1 : (s.owed_start.val + s.owed_len.val - cap) % cap =
          s.owed_start.val + s.owed_len.val - cap := Nat.mod_eq_of_lt (by omega)
      have h2 : s.owed_start.val + s.owed_len.val =
          (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
      show _ = (s.owed_start.val + s.owed_len.val) % cap
      conv_rhs => rw [h2, Nat.add_mod_right, h1]
    · have hltv : at_.val < cap := by
        have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at_.val := hge; omega
      refine ⟨at_, by simp only [hge, ↓reduceIte], ?_⟩
      rw [hatv]; exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨at1, hat1, hat1v⟩ := hat1_ex
  have hat1_lt : at1.val < ((owedLaw laws).view s.owed).length := by
    rw [hat1v]; exact Nat.mod_lt _ (by omega)
  obtain ⟨places1, hupd, hupd_eq⟩ :=
    ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
  have hlen1 : places1.length = cap := by rw [hupd_eq]; simp [Slice.length, cap]
  obtain ⟨i, hi, hiv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have hiv' : i.val = s.owed_len.val + 1 := by simpa using hiv
  let s2 : Tcp M Bf Rn Rw Ow := { s with owed := back places1, owed_len := i }
  have hq : Tcp.queue_owed mem s item = ok (true, s2) :=
    (TcpEffect.queue_owed_effect mem s item _).mpr
      (.queued hmut (show s.owed_len < Slice.len ((owedLaw laws).view s.owed) from
          (show s.owed_len.val < (Slice.len ((owedLaw laws).view s.owed)).val by omega))
        hat hat1 hupd hi)
  refine ⟨s2, hq, rfl, hiv', ?_, ?_⟩
  · change ((owedLaw laws).view (back places1)).length = cap
    rw [hback places1 hlen1]; exact hlen1
  · intro j hj
    change ((owedLaw laws).view (back places1)).val[j]? = _
    rw [hback places1 hlen1, hupd_eq, Slice.set_val_eq]
    by_cases hjeq : j = idx
    · rw [ite_eq_left hjeq, hjeq, ← hat1v]
      exact List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)
    · rw [ite_eq_right hjeq]
      exact List.getElem?_set_ne (by rw [hat1v]; exact Ne.symm hjeq)

end TcpLayerTopInv
