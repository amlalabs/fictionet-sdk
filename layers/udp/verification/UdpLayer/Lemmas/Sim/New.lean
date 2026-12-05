import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Record.Build.BootstrapMode

/-! # Constructor (`Udp::new`): its loops

`queues_fit_loop_spec`, `new_loop_spec`, `any_group_loop_spec` and
`source4_of_loop_spec` state the loops of `Udp::new`, and
`new_configures_bootstrap` the bootstrap mode it sets. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => rw [bind_tc_ok] at h; exact ⟨a, rfl, h⟩
  | vis e k => rw [bind_tc_vis] at h; exact absurd h.symm ok_not_vis
  | div =>
    rw [bind_tc_div] at h
    exact absurd h.symm (by intro h'; have := congrArg Result.match h'; simp at this)

/-- The slices behind a socket's receive and send queues. -/
structure QueueSlices where
  /-- The receive queue's metadata. -/
  rxm : Slice Meta
  /-- The receive queue's payload. -/
  rxp : Slice U8
  /-- The send queue's metadata. -/
  txm : Slice Meta
  /-- The send queue's payload. -/
  txp : Slice U8

/-- The slices `o` are those of socket `sock`'s queues, and meet `layout` and
fit `half`. -/
structure QueuesFit (sock : Socket M P) (layout : memory.Layout) (half : Usize) (o : QueueSlices) :
    Prop where
  /-- The receive queue's metadata. -/
  rx_meta : refM.as_ref sock.rx.meta = ok o.rxm
  /-- The receive queue's payload. -/
  rx_payload : refP.as_ref sock.rx.payload = ok o.rxp
  /-- The send queue's metadata. -/
  tx_meta : refM.as_ref sock.tx.meta = ok o.txm
  /-- The send queue's payload. -/
  tx_payload : refP.as_ref sock.tx.payload = ok o.txp
  /-- The receive metadata holds the layout's entries. -/
  rx_entries : layout.entries.val ≤ o.rxm.length
  /-- The receive metadata fits `half`. -/
  rx_meta_half : o.rxm.length ≤ half.val
  /-- The send metadata holds the layout's entries. -/
  tx_entries : layout.entries.val ≤ o.txm.length
  /-- The send metadata fits `half`. -/
  tx_meta_half : o.txm.length ≤ half.val
  /-- The receive payload holds the layout's octets. -/
  rx_bytes : layout.payload_bytes.val ≤ o.rxp.length
  /-- The receive payload fits `half`. -/
  rx_payload_half : o.rxp.length ≤ half.val
  /-- The send payload holds the layout's octets. -/
  tx_bytes : layout.payload_bytes.val ≤ o.txp.length
  /-- The send payload fits `half`. -/
  tx_payload_half : o.txp.length ≤ half.val

/-- When `memory.queues_fit_loop` returns `ok true`, every populated socket
from `at'` up to `count` has receive and send queues whose metadata and payload
slices meet `layout` and fit `half`. -/
theorem queues_fit_loop_spec
    (rows : R) (layout : memory.Layout) (half count : Usize) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      memory.queues_fit_loop refM refP rowsI rows layout half count at' = ok true →
      ∀ (i : Usize) (sock : Socket M P), at'.val ≤ i.val → i.val < count.val →
        rowsI.row rows i = ok (some sock) →
        ∃ o : QueueSlices, QueuesFit refM refP sock layout half o := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle _ i _ hi1 hi2 _; omega
  | succ k ih =>
    intro at' hk hle hloop i sock hi1 hi2 hsi
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    rw [memory.queues_fit_loop] at hloop
    simp only [hlt, ↓reduceIte] at hloop
    obtain ⟨o, hro, hloop⟩ := bind_eq_ok hloop
    rcases o with _ | row
    · obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
      rw [hat1, bind_ok] at hloop
      by_cases e : i = at'
      · subst e; rw [hro] at hsi; simp at hsi
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact ih at1 (by omega) (by omega) hloop i sock (by omega) hi2 hsi
    · obtain ⟨rxm, hrxm, hloop⟩ := bind_eq_ok hloop
      obtain ⟨txm, htxm, hloop⟩ := bind_eq_ok hloop
      obtain ⟨rxp, hrxp, hloop⟩ := bind_eq_ok hloop
      obtain ⟨txp, htxp, hloop⟩ := bind_eq_ok hloop
      split at hloop; · simp at hloop
      split at hloop; · simp at hloop
      split at hloop; · simp at hloop
      split at hloop; · simp at hloop
      rename_i hc1 hc2 hc3 hc4
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
      rw [hat1, bind_ok] at hloop
      by_cases e : i = at'
      · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        have h1 := slice_len_val rxm
        have h2 := slice_len_val txm
        have h3 := slice_len_val rxp
        have h4 := slice_len_val txp
        have hb1 : layout.entries.val ≤ rxm.length ∧ rxm.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc1
          have : ¬ (Slice.len rxm).val < layout.entries.val := hc1.1
          have : ¬ half.val < (Slice.len rxm).val := hc1.2
          omega
        have hb2 : layout.entries.val ≤ txm.length ∧ txm.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc2
          have : ¬ (Slice.len txm).val < layout.entries.val := hc2.1
          have : ¬ half.val < (Slice.len txm).val := hc2.2
          omega
        have hb3 : layout.payload_bytes.val ≤ rxp.length ∧ rxp.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc3
          have : ¬ (Slice.len rxp).val < layout.payload_bytes.val := hc3.1
          have : ¬ half.val < (Slice.len rxp).val := hc3.2
          omega
        have hb4 : layout.payload_bytes.val ≤ txp.length ∧ txp.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc4
          have : ¬ (Slice.len txp).val < layout.payload_bytes.val := hc4.1
          have : ¬ half.val < (Slice.len txp).val := hc4.2
          omega
        exact ⟨{ rxm := rxm, rxp := rxp, txm := txm, txp := txp },
          { rx_meta := hrxm, rx_payload := hrxp, tx_meta := htxm, tx_payload := htxp
            rx_entries := hb1.1, rx_meta_half := hb1.2, tx_entries := hb2.1, tx_meta_half := hb2.2
            rx_bytes := hb3.1, rx_payload_half := hb3.2, tx_bytes := hb4.1, tx_payload_half := hb4.2 }⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact ih at1 (by omega) (by omega) hloop i sock (by omega) hi2 hsi

/-- What `Udp.new_loop` from `at'` leaves of the rows `rows`: the rows
`rows'` it answers, with the same count and slot count, the places before
`at'` unchanged, and each populated place from `at'` on a closed socket over
the same slices. -/
structure NewLoopOut (count : Usize) (rows : R) (at' : Usize) (rows' : R) : Prop where
  /-- The loop answers `rows'`. -/
  loop : Udp.new_loop mem count rows at' = ok rows'
  /-- The row count. -/
  row_count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows' = ok count
  /-- The slot count. -/
  slots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows' = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows
  /-- The places before `at'`. -/
  before : ∀ i, i.val < at'.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i
  /-- The places from `at'` on. -/
  after : ∀ i, at'.val ≤ i.val → i.val < count.val →
    (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none) ∧
    (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some
      (Socket.mk 0#u16 false none SourceCheck.Unchecked SourceCheck.Unchecked none Bootstrap.Off
        (Queue.mk sock.rx.meta sock.rx.payload 0#usize 0#usize 0#usize)
        (Queue.mk sock.tx.meta sock.tx.payload 0#usize 0#usize 0#usize))))

/-- `Udp.new_loop` closes and clears every populated socket from `at'` up to
`count`, preserving row count, slot count, and every slice's backing buffer. -/
theorem new_loop_spec
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (count : Usize) :
    ∀ (k : Nat) (at' : Usize) (rows : R), count.val - at'.val = k → at'.val ≤ count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok count →
      ∃ rows', NewLoopOut mem count rows at' rows' := by
  intro k
  induction k with
  | zero =>
    intro at' rows hk hle hcnt
    have hlt : ¬ at' < count := by scalar_tac
    refine ⟨rows, { loop := (by rw [Udp.new_loop]; simp [hlt]), row_count := hcnt, slots := rfl, before := (fun _ _ => rfl), after := (fun i hi1 hi2 => by omega) }⟩
  | succ k ih =>
    intro at' rows hk hle hcnt
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hrowAt⟩ := hRows.law.agree rows at'
    have hro := hrowAt.row
    have hrm := hrowAt.row_mut
    rcases o with _ | sock
    · have hback := hRows.none_back rows at' back hrm
      obtain ⟨rows', hnl'⟩ :=
        ih at1 rows (by omega) (by omega) hcnt
      have hloop := hnl'.loop
      have hcnt' := hnl'.row_count
      have hslots' := hnl'.slots
      have hpre := hnl'.before
      have hpost := hnl'.after
      refine ⟨rows', { loop := (by rw [Udp.new_loop]; simp [hlt, hrm, hback, hat1, hloop]), row_count := hcnt', slots := hslots', before := (fun i hi => hpre i (by omega)), after := (fun i hi1 hi2 => ?_) }⟩
      by_cases e : i = at'
      · subst e
        exact ⟨fun _ => (hpre i (by omega)).trans hro, fun sock hs => by rw [hro] at hs; simp at hs⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact hpost i (by omega) hi2
    · set sock1 : Socket M P :=
        Socket.mk 0#u16 false none SourceCheck.Unchecked SourceCheck.Unchecked none Bootstrap.Off
          (Queue.mk sock.rx.meta sock.rx.payload 0#usize 0#usize 0#usize)
          (Queue.mk sock.tx.meta sock.tx.payload 0#usize 0#usize 0#usize) with hsock1
      have hclose : Socket.close mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock =
          ok (Socket.mk 0#u16 sock.deferred none SourceCheck.Unchecked SourceCheck.Unchecked none
            Bootstrap.Off (Queue.mk sock.rx.meta sock.rx.payload 0#usize 0#usize 0#usize) sock.tx) := by
        unfold Socket.close Queue.clear; simp
      have hclear : Queue.clear mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx =
          ok (Queue.mk sock.tx.meta sock.tx.payload 0#usize 0#usize 0#usize) := rfl
      have hwrit := hRows.law.write rows at' sock back hrm sock1
      have hcnt1 := hwrit.count
      have hrow1 := hwrit.rows
      have hslots1 : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some sock1)) =
          Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows :=
        udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hcnt hro hrm
      obtain ⟨rows', hnl⟩ :=
        ih at1 (back (some sock1)) (by omega) (by omega) (by rw [hcnt1, hcnt])
      have hloop := hnl.loop
      have hcnt' := hnl.row_count
      have hslots' := hnl.slots
      have hpre := hnl.before
      have hpost := hnl.after
      refine ⟨rows', { loop := ?_, row_count := hcnt', slots := (by rw [hslots', hslots1]), before := (fun i hi => ?_), after := (fun i hi1 hi2 => ?_) }⟩
      · rw [Udp.new_loop]
        simp [hlt, hrm, hclose, hclear, hat1, hsock1]
        exact hloop
      · rw [hpre i (by omega), hrow1, ite_eq_right (fun e => by subst e; omega)]
      · by_cases e : i = at'
        · subst e
          refine ⟨fun h => by rw [hro] at h; simp at h, fun sock' hs => ?_⟩
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
          rw [hpre i (by omega), hrow1]; simp [hsock1]
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          have hri := hpost i (by omega) hi2
          rw [hrow1, ite_eq_right e] at hri
          exact hri

theorem any_group_loop_spec (a : memory.Addresses) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k →
      ∃ b, any_group_loop a at' = ok b ∧ (b = false →
        ∀ j, at'.val ≤ j → (∀ x, a.v4.val[j]? = some x → group4 x = ok false) ∧
          (∀ x, a.v6.val[j]? = some x → group6 x = ok false)) := by
  have h4len : a.v4.val.length = 4 := a.v4.property
  have h6len : a.v6.val.length = 4 := a.v6.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, fun _ j hj => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · rw [any_group_loop]
      have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
      simp only [this, ↓reduceIte]
    · have := (List.getElem?_eq_some_iff.1 hx).1; omega
    · have := (List.getElem?_eq_some_iff.1 hx).1; omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt4 : at'.val < a.v4.length := by simp [h4len]; scalar_tac
    have hlt6 : at'.val < a.v6.length := by simp [h6len]; scalar_tac
    obtain ⟨x4, hx4, hx4v⟩ := ok_of_spec (Std.Array.index_usize_spec a.v4 at' hlt4)
    obtain ⟨x6, hx6, hx6v⟩ := ok_of_spec (Std.Array.index_usize_spec a.v6 at' hlt6)
    obtain ⟨g4, hg4, -⟩ := group4_spec x4
    obtain ⟨g6, hg6, -⟩ := group6_spec x6
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : (g4 || g6) = true
    · refine ⟨true, ?_, fun h => by cases h⟩
      rw [any_group_loop]; simp only [hlt, ↓reduceIte, hx4, hg4, hx6, hg6, bind_ok, hc]
    · refine ⟨r, ?_, fun hrf j hj => ?_⟩
      · rw [any_group_loop]
        simp only [hlt, ↓reduceIte, hx4, hg4, hx6, hg6, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        by_cases e : j = at'.val
        · subst e
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rw [List.getElem?_eq_getElem (by simpa using hlt4), Option.some.injEq] at hx
            have : x = x4 := by rw [← hx, hx4v]
            rw [this, hg4, hc.1]
          · rw [List.getElem?_eq_getElem (by simpa using hlt6), Option.some.injEq] at hx
            have : x = x6 := by rw [← hx, hx6v]
            rw [this, hg6, hc.2]
        · exact hrv hrf j (by simp at hat1v; omega)

/-- `any_group` answers `false` on addresses none of which is a group address. -/
theorem any_group_loop_false (a : memory.Addresses)
    (h4 : ∀ x ∈ a.v4.val, group4 x = ok false) (h6 : ∀ x ∈ a.v6.val, group6 x = ok false) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k → any_group_loop a at' = ok false := by
  have h4len : a.v4.val.length = 4 := a.v4.property
  have h6len : a.v6.val.length = 4 := a.v6.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    rw [any_group_loop]
    have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    simp only [this, ↓reduceIte]
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt4 : at'.val < a.v4.length := by simp [h4len]; scalar_tac
    have hlt6 : at'.val < a.v6.length := by simp [h6len]; scalar_tac
    obtain ⟨x4, hx4, hx4v⟩ := ok_of_spec (Std.Array.index_usize_spec a.v4 at' hlt4)
    obtain ⟨x6, hx6, hx6v⟩ := ok_of_spec (Std.Array.index_usize_spec a.v6 at' hlt6)
    have hg4 : group4 x4 = ok false := h4 x4 (by rw [hx4v]; exact List.getElem_mem _)
    have hg6 : group6 x6 = ok false := h6 x6 (by rw [hx6v]; exact List.getElem_mem _)
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [any_group_loop]
    simp only [hlt, ↓reduceIte, hx4, hg4, hx6, hg6, bind_ok, Bool.or_self, Bool.false_eq_true, hat1]
    exact ih at1 (by simp at hat1v; omega)

/-- `any_group` finds no group address among the host's addresses. -/
theorem any_group_spec (a : memory.Addresses) :
    ∃ b, any_group a = ok b ∧ (b = false →
      (∀ x ∈ a.v4.val, group4 x = ok false) ∧ ∀ x ∈ a.v6.val, group6 x = ok false) := by
  obtain ⟨b, hb, hbv⟩ := any_group_loop_spec a 4 0#usize rfl
  refine ⟨b, by unfold any_group; exact hb, fun hf => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact (hbv hf j (Nat.zero_le _)).1 x hj
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact (hbv hf j (Nat.zero_le _)).2 x hj

theorem source4_of_loop_spec (ad : memory.Addresses) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k →
      ∃ i, source4_of_loop ad at' = ok i ∧ (i ≠ 0#u32 → group4 i = ok false) ∧
        (i = 0#u32 → ∀ j x, at'.val ≤ j → ad.v4.val[j]? = some x → x = 0#u32 ∨ group4 x = ok true) := by
  have hlen : ad.v4.val.length = 4 := ad.v4.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨0#u32, ?_, fun h => absurd rfl h, fun _ j x hj hx => ?_⟩
    · rw [source4_of_loop]
      have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
      simp only [this, ↓reduceIte]
    · have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt' : at'.val < ad.v4.length := by simp [hlen]; scalar_tac
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Std.Array.index_usize_spec ad.v4 at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨g, hg, -⟩ := group4_spec x
    obtain ⟨r, hr, hr1, hr2⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : x ≠ 0#u32 ∧ g = false
    · refine ⟨x, ?_, fun _ => by rw [hg, hc.2], fun h => absurd h hc.1⟩
      have hxv0 : ¬ x.val = 0 := fun h => hc.1 (UScalar.eq_of_val_eq (by simpa using h))
      rw [source4_of_loop]; simp [hlt, hx, hg, hc.1, hc.2, hxv0]
    · refine ⟨r, ?_, hr1, fun h0 j y hj hy => ?_⟩
      · rw [source4_of_loop]
        have hcond : x = 0#u32 ∨ g = true := by
          by_cases hx0 : x = 0#u32
          · exact Or.inl hx0
          · right; cases g
            · exact absurd ⟨hx0, rfl⟩ hc
            · rfl
        rcases hcond with h | h
        · subst h; simp [hlt, hx, hg, hat1, hr]
        · simp [hlt, hx, hg, h, hat1, hr]
      · by_cases e : j = at'.val
        · subst e
          rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hy
          rw [← hy, ← hxv]
          by_cases hx0 : x = 0#u32
          · exact Or.inl hx0
          · right; rw [hg]; cases g
            · exact absurd ⟨hx0, rfl⟩ hc
            · rfl
        · exact hr2 h0 j y (by simp at hat1v; omega) hy

theorem source4_of_spec (s4 : U32) (ad : memory.Addresses) :
    ∃ i, source4_of s4 ad = ok i ∧ (s4 ≠ 0#u32 → i = s4) ∧
      (s4 = 0#u32 → (i ≠ 0#u32 → group4 i = ok false) ∧
        (i = 0#u32 → ∀ x ∈ ad.v4.val, x = 0#u32 ∨ group4 x = ok true)) := by
  by_cases h0 : s4 = 0#u32
  · obtain ⟨i, hi, h1, h2⟩ := source4_of_loop_spec ad 4 0#usize rfl
    refine ⟨i, by unfold source4_of; simp [h0, hi], fun h => absurd h0 h, fun _ => ⟨h1, fun hi0 x hx => ?_⟩⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact h2 hi0 j x (Nat.zero_le _) hj
  · exact ⟨s4, by unfold source4_of; simp [h0], fun _ => rfl, fun h => absurd h h0⟩

/-- Successful construction reads and records the memory's bootstrap capability. -/
theorem new_configures_bootstrap
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) (start : Udp.new mem config host arenas = ok (some s₀)) :
    mem.BOOTSTRAP = ok s₀.bootstrap.mode := by
  unfold Udp.new at start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start
  · obtain ⟨_, _, start⟩ := bind_eq_ok start
    obtain ⟨_, _, start⟩ := bind_eq_ok start
    obtain ⟨_, _, start⟩ := bind_eq_ok start
    obtain ⟨mode, configured, start⟩ := bind_eq_ok start
    unfold BootstrapMode.configured at configured
    obtain ⟨b, memoryMode, configured⟩ := bind_eq_ok configured
    have modeValue : mode = (UdpBuild.bootstrapMode b) := (Result.ok_injective configured).symm
    have stored : s₀.bootstrap = mode := by
      have frame := congrArg (fun value => value.bootstrap) (Option.some.inj (Result.ok_injective start))
      exact frame.symm
    rw [stored, modeValue]
    exact memoryMode
  · simp at start

end UdpLayerSim
