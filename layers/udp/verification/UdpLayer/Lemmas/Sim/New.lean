import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Record.Build.BootstrapMode
import UdpLayer.Effect.SocketClose
import UdpLayer.Effect.AnyGroup
import UdpLayer.Effect.Source4Of

/-! # Constructor (`Udp::new`): its loops

`queues_fit_loop_spec` and `new_loop_spec` state the loops of `Udp::new`,
`anyGroupOf_false` and `source4Of_spec` what its reads of the host's
addresses answer (`any_group`, `source4_of`), and `new_configures_bootstrap`
the bootstrap mode it sets. -/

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
      { UdpQueue.closed sock with deferred := false, tx := UdpQueue.cleared sock.tx, wait_v6 := .None }))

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
        { UdpQueue.closed sock with deferred := false, tx := UdpQueue.cleared sock.tx, wait_v6 := .None } with hsock1
      have hclose := UdpQueue.close_eq mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock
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
        simp [hlt, hrm, hclose, UdpQueue.clear_eq, hat1]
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

/-- No host address is a group address when `any_group` says so. -/
theorem anyGroupOf_false (a : UdpEffect.AddressLists) (h : UdpEffect.anyGroupOf a = false) :
    (∀ x ∈ a.v4.val, group4 x = ok false) ∧ ∀ x ∈ a.v6.val, group6 x = ok false := by
  simp only [UdpEffect.anyGroupOf, Bool.or_eq_false_iff, List.any_eq_false] at h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [UdpEffect.group4_eq]; simpa using h.1 x hx
  · rw [UdpEffect.group6_eq]; simpa using h.2 x hx

/-- The interface's IPv4 source `Udp::new` takes (`source4Of`): the
configured one, or while that is `0` a held IPv4 address that is no group
address, or `0` when every held one is `0` or a group address. -/
theorem source4Of_spec (s4 : U32) (a : UdpEffect.AddressLists) :
    (s4 ≠ 0#u32 → UdpEffect.source4Of s4 a = s4) ∧
      (s4 = 0#u32 →
        (UdpEffect.source4Of s4 a ≠ 0#u32 → group4 (UdpEffect.source4Of s4 a) = ok false) ∧
        (UdpEffect.source4Of s4 a = 0#u32 → ∀ x ∈ a.v4.val, x = 0#u32 ∨ group4 x = ok true)) := by
  unfold UdpEffect.source4Of
  by_cases h0 : s4 = 0#u32
  · have hne : (s4 != 0#u32) = false := by simp [h0]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => absurd h0 h, fun _ => ⟨fun hi => ?_, fun hi x hx => ?_⟩⟩
    · rcases hf : a.v4.val.find? UdpEffect.source4Test with _ | y
      · rw [hf] at hi; exact absurd rfl hi
      · have ht := List.find?_some hf
        simp only [UdpEffect.source4Test, Bool.and_eq_true, bne_iff_ne, ne_eq,
          decide_eq_true_eq] at ht
        simp only [Option.getD_some]
        rw [UdpEffect.group4_eq]; simpa using ht.2
    · by_cases hx0 : x = 0#u32
      · exact Or.inl hx0
      · right
        rw [UdpEffect.group4_eq]
        rcases hf : a.v4.val.find? UdpEffect.source4Test with _ | y
        · have := List.find?_eq_none.1 hf x hx
          simp only [UdpEffect.source4Test, Bool.and_eq_true, bne_iff_ne, ne_eq,
            decide_eq_true_eq, not_and, Decidable.not_not] at this
          simpa using this hx0
        · rw [hf] at hi
          simp only [Option.getD_some] at hi
          have ht := List.find?_some hf
          rw [hi] at ht
          simp [UdpEffect.source4Test] at ht
  · simp [h0]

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
