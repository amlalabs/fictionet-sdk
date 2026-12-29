import UdpLayer.Effect.BootstrapModeConfigured
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Record.Build.BootstrapMode
import UdpLayer.Record.Build.Udp
import UdpLayer.Effect.SocketClose
import UdpLayer.Effect.AnyGroup
import UdpLayer.Effect.Source4Of
import UdpLayer.Top.QueuesFit
import CoreProofs.Effect.Sizes.SatMulUsize

/-! # Constructor (`Udp::new`)

`new_start` and `new_answers` say what `Udp::new` takes and the state it starts
in, `new_returns` that a refusal is an answer too; `queues_fit_loop_spec` and `new_loop_spec` state its loops,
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

/-- When `memory.queues_fit_loop` returns `ok true`, every place from `at'` up
to `count` holds a socket whose receive and send queues have metadata and
payload slices of the sizes of `layout` and fit `half`. -/
theorem queues_fit_loop_spec
    (rows : R) (layout : memory.Layout) (half count : Usize) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      memory.queues_fit_loop refM refP rowsI rows layout half count at' = ok true →
      ∀ (i : Usize), at'.val ≤ i.val → i.val < count.val →
        ∃ (sock : Socket M P) (o : QueueSlices),
          rowsI.row rows i = ok (some sock) ∧
          QueuesFit refM refP sock layout.entries.val layout.payload_bytes.val half.val o := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle _ i hi1 hi2; omega
  | succ k ih =>
    intro at' hk hle hloop i hi1 hi2
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    rw [memory.queues_fit_loop] at hloop
    simp only [hlt, ↓reduceIte] at hloop
    obtain ⟨o, hro, hloop⟩ := bind_eq_ok hloop
    rcases o with _ | row
    · simp at hloop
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
      · subst e
        have h1 := slice_len_val rxm
        have h2 := slice_len_val txm
        have h3 := slice_len_val rxp
        have h4 := slice_len_val txp
        have hb1 : rxm.length = layout.entries.val ∧ rxm.length ≤ half.val := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Decidable.not_not, decide_eq_true_eq, not_or] at hc1
          have : (Slice.len rxm).val = layout.entries.val := congrArg UScalar.val hc1.1
          have : ¬ half.val < (Slice.len rxm).val := hc1.2
          omega
        have hb2 : txm.length = layout.entries.val ∧ txm.length ≤ half.val := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Decidable.not_not, decide_eq_true_eq, not_or] at hc2
          have : (Slice.len txm).val = layout.entries.val := congrArg UScalar.val hc2.1
          have : ¬ half.val < (Slice.len txm).val := hc2.2
          omega
        have hb3 : rxp.length = layout.payload_bytes.val ∧ rxp.length ≤ half.val := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Decidable.not_not, decide_eq_true_eq, not_or] at hc3
          have : (Slice.len rxp).val = layout.payload_bytes.val := congrArg UScalar.val hc3.1
          have : ¬ half.val < (Slice.len rxp).val := hc3.2
          omega
        have hb4 : txp.length = layout.payload_bytes.val ∧ txp.length ≤ half.val := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Decidable.not_not, decide_eq_true_eq, not_or] at hc4
          have : (Slice.len txp).val = layout.payload_bytes.val := congrArg UScalar.val hc4.1
          have : ¬ half.val < (Slice.len txp).val := hc4.2
          omega
        exact ⟨row, { rxm := rxm, rxp := rxp, txm := txm, txp := txp }, hro,
          { rx_meta := hrxm, rx_payload := hrxp, tx_meta := htxm, tx_payload := htxp
            rx_entries := hb1.1, rx_meta_half := hb1.2, tx_entries := hb2.1, tx_meta_half := hb2.2
            rx_bytes := hb3.1, rx_payload_half := hb3.2, tx_bytes := hb4.1, tx_payload_half := hb4.2 }⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact ih at1 (by omega) (by omega) hloop i (by omega) hi2

/-- The converse: when every place below `count` holds a socket whose queues
have the layout's sizes and fit `half`, `memory.queues_fit_loop` answers `true`. -/
private theorem queues_fit_loop_of (rows : R) (layout : memory.Layout) (half count : Usize)
    (populated : ∀ (i : Usize), i.val < count.val →
      ∃ sock : Socket M P, rowsI.row rows i = ok (some sock))
    (fits : ∀ (i : Usize) (sock : Socket M P), i.val < count.val →
      rowsI.row rows i = ok (some sock) →
      ∃ o : QueueSlices, QueuesFit refM refP sock layout.entries.val layout.payload_bytes.val half.val o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      memory.queues_fit_loop refM refP rowsI rows layout half count at' = ok true := by
  intro k
  induction k with
  | zero =>
    intro at' left
    rw [memory.queues_fit_loop, ite_eq_right (by scalar_tac : ¬ at' < count)]
  | succ k ih =>
    intro at' left
    have inside : at'.val < count.val := by omega
    obtain ⟨at1, added, value⟩ := usize_succ at' count inside
    have rest := ih at1 (by omega)
    obtain ⟨sock, read⟩ := populated at' inside
    rw [memory.queues_fit_loop, ite_eq_left (show at' < count from inside), read, bind_ok]
    obtain ⟨o, fit⟩ := fits at' sock inside read
    have within : ∀ {T : Type} (l : Slice T) (size : Usize), l.length = size.val → l.length ≤ half.val →
        ((Slice.len l != size) || (Slice.len l > half)) = false := by
      intro T l size sized high
      have len := slice_len_val l
      rw [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
      exact ⟨UScalar.eq_of_val_eq (len.trans sized), by change ¬ half.val < (Slice.len l).val; omega⟩
    simp only [fit.rx_meta, fit.tx_meta, fit.rx_payload, fit.tx_payload, bind_ok,
      within _ _ fit.rx_entries fit.rx_meta_half, within _ _ fit.tx_entries fit.tx_meta_half,
      within _ _ fit.rx_bytes fit.rx_payload_half, within _ _ fit.tx_bytes fit.tx_payload_half,
      Bool.false_eq_true, ↓reduceIte, added, rest]

/-- On rows whose queues can be read, of any sizes, `memory.queues_fit_loop` answers. -/
private theorem queues_fit_loop_returns (rows : R) (layout : memory.Layout) (half count : Usize)
    (reads : ∀ i, ∃ o, rowsI.row rows i = ok o)
    (slices : ∀ (i : Usize) (sock : Socket M P), i.val < count.val → rowsI.row rows i = ok (some sock) →
      ∃ rxm rxp txm txp, refM.as_ref sock.rx.meta = ok rxm ∧ refP.as_ref sock.rx.payload = ok rxp ∧
        refM.as_ref sock.tx.meta = ok txm ∧ refP.as_ref sock.tx.payload = ok txp) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ fits, memory.queues_fit_loop refM refP rowsI rows layout half count at' = ok fits := by
  intro k
  induction k with
  | zero =>
    intro at' left
    rw [memory.queues_fit_loop, ite_eq_right (by scalar_tac : ¬ at' < count)]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro at' left
    have inside : at'.val < count.val := by omega
    obtain ⟨at1, added, value⟩ := usize_succ at' count inside
    have rest := ih at1 (by omega)
    obtain ⟨o, read⟩ := reads at'
    rw [memory.queues_fit_loop, ite_eq_left (show at' < count from inside), read, bind_ok]
    cases o with
    | none => exact ⟨false, rfl⟩
    | some sock =>
      obtain ⟨_, _, _, _, rxm, rxp, txm, txp⟩ := slices at' sock inside read
      simp only [rxm, rxp, txm, txp, added, bind_ok]
      repeat' split
      all_goals first | exact ⟨_, rfl⟩ | exact rest

/-- `part` of the rows stays when a socket is written in its place. -/
def WritesKeep {R T α : Type} (rows : fictionet_core.layer.Rows R T) (part : R → α) : Prop :=
  ∀ t i row back row', rows.row_mut t i = ok (some row, back) → part (back (some row')) = part t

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
  /-- What no write of a socket changes. -/
  kept : ∀ {α : Type} (part : R → α), WritesKeep mem.fictionet_corelayerRowsSelf_RowsSocketInst part → part rows' = part rows
  /-- The places before `at'`. -/
  before : ∀ i, i.val < at'.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i
  /-- The places from `at'` on. -/
  after : ∀ i, at'.val ≤ i.val → i.val < count.val →
    (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none) ∧
    (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some
      { UdpQueue.closed sock with waiting := 0#usize, tx := UdpQueue.cleared sock.tx }))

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
    refine ⟨rows, { loop := (by rw [Udp.new_loop]; simp [hlt]), row_count := hcnt, slots := rfl, kept := fun _ _ => rfl, before := (fun _ _ => rfl), after := (fun i hi1 hi2 => by omega) }⟩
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
      have hpre := hnl'.before
      have hpost := hnl'.after
      refine ⟨rows', { hnl' with loop := (by rw [Udp.new_loop]; simp [hlt, hrm, hback, hat1, hloop]), before := (fun i hi => hpre i (by omega)), after := (fun i hi1 hi2 => ?_) }⟩
      by_cases e : i = at'
      · subst e
        exact ⟨fun _ => (hpre i (by omega)).trans hro, fun sock hs => by rw [hro] at hs; simp at hs⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact hpost i (by omega) hi2
    · set sock1 : Socket M P :=
        { UdpQueue.closed sock with waiting := 0#usize, tx := UdpQueue.cleared sock.tx } with hsock1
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
      have hslots' := hnl.slots
      have hpre := hnl.before
      have hpost := hnl.after
      refine ⟨rows', { hnl with loop := ?_, slots := (by rw [hslots', hslots1]), kept := fun part keep => (hnl.kept part keep).trans (keep _ _ _ _ _ hrm), before := (fun i hi => ?_), after := (fun i hi1 hi2 => ?_) }⟩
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

/-- What `Udp::new` takes: at least one entry a queue and room for the largest
datagram a host must receive; sources and held addresses that are no group
address, `any_ip` off; as many rows as configured; and queues over slices of
the configured entries and octets, none past half the address space. -/
structure NewAccepts (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas X M P R AD) (b : Bootstrap) (ad : UdpEffect.AddressLists) (n : Usize) :
    Prop where
  /-- Each queue has an entry. -/
  entries : config.entries ≠ 0#usize
  /-- Each queue has room for the datagram every host must receive. -/
  payload : Udp.Host.minReceiveBuffer false ≤ config.payload_bytes.val
  /-- All entries together are a size below `usize::MAX`. -/
  entries_total : 2 * config.sockets.val * config.entries.val < Usize.max
  /-- All payload octets together are a size below `usize::MAX`. -/
  payload_total : 2 * config.sockets.val * config.payload_bytes.val < Usize.max
  /-- The IPv4 source is no group address. -/
  source4 : host.source4 ≠ 0#u32 → group4 host.source4 = ok false
  /-- The IPv6 source is no group address. -/
  source6 : host.source6 ≠ 0#u128 → group6 host.source6 = ok false
  /-- The host's addresses. -/
  addresses : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses ad
  /-- None is a group address. -/
  no_group : UdpEffect.anyGroupOf ad = false
  /-- `any_ip` is off. -/
  any_ip : ad.any_ip = false
  /-- The row count. -/
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n
  /-- There is a row for each configured socket. -/
  sockets : config.sockets.val ≤ n.val
  /-- Every place below the row count holds a socket. -/
  populated : ∀ (i : Usize), i.val < n.val →
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock)
  /-- Each socket's queues have the configured sizes. -/
  queues : ∀ (i : Usize) sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
    ∃ o, QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock config.entries.val config.payload_bytes.val (Usize.max / 2) o
  /-- The memory's bootstrap capability. -/
  mode : mem.BOOTSTRAP = ok b

/-- The rows `Udp::new` starts with: those of the arenas, every socket closed. -/
structure NewRows (rows : R) (n : Usize) (rows' : R) : Prop where
  /-- The row count. -/
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows' = ok n
  /-- The slot count. -/
  slots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows' =
    Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows
  /-- What no write of a socket changes. -/
  kept : ∀ {α : Type} (part : R → α), WritesKeep mem.fictionet_corelayerRowsSelf_RowsSocketInst part → part rows' = part rows
  /-- An empty place stays empty, a socket is closed over the same slices. -/
  closed : ∀ i, i.val < n.val →
    (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none) ∧
    ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some
        { UdpQueue.closed sock with
          waiting := 0#usize, tx := UdpQueue.cleared sock.tx })

/-- The state `Udp::new` starts in, on what it took. -/
structure NewState (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD) (b : Bootstrap)
    (ad : UdpEffect.AddressLists) (n : Usize) (s : Udp X M P R AD) : Prop where
  /-- Every field but the rows. -/
  fields : s = UdpBuild.udp s.rows arenas.addresses host.size4_max host.size6_max
    (source4 := UdpEffect.source4Of host.source4 ad) (source6 := host.source6)
    (ephemeral_key := host.ephemeral_key) (bootstrap := UdpBuild.bootstrapMode b) (config := config)
  /-- The rows. -/
  rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst → NewRows mem arenas.rows n s.rows

/-- A queue total, the product of twice the sockets and a size saturated, is
other than `usize::MAX` exactly when the product is below it. -/
private theorem total_ne_max (sockets size : Usize) :
    CoreEffect.satMul (CoreEffect.satMul 2#usize sockets) size ≠ core.num.Usize.MAX ↔
      2 * sockets.val * size.val < Usize.max := by
  have top : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  have two : (2#usize).val = 2 := rfl
  have apart : ∀ x : Usize, x ≠ core.num.Usize.MAX ↔ x.val ≠ Usize.max := fun x =>
    ⟨fun ne eq => ne (UScalar.eq_of_val_eq (eq.trans top.symm)), fun ne eq => ne (eq ▸ top)⟩
  rw [apart, CoreEffect.satMul_val, CoreEffect.satMul_val, two]
  rcases Nat.lt_or_ge (2 * sockets.val) Usize.max with small | big
  · rw [Nat.min_eq_left (Nat.le_of_lt small)]
    omega
  · rw [Nat.min_eq_right big]
    rcases Nat.eq_zero_or_pos size.val with zero | some_
    · have room : 0 < Usize.max := by scalar_tac
      rw [zero]
      omega
    · have least : Usize.max ≤ Usize.max * size.val := Nat.le_mul_of_pos_right _ some_
      have more : Usize.max * size.val ≤ 2 * sockets.val * size.val := Nat.mul_le_mul_right _ big
      omega

/-- `layout` always answers: the sizes of `config`, and two totals, each other
than `usize::MAX` exactly when its product is below it. -/
private theorem layout_ok (config : memory.Config) :
    ∃ need, memory.layout config = ok need ∧
      need.rows = config.sockets ∧ need.entries = config.entries ∧
      need.payload_bytes = config.payload_bytes ∧
      (need.entries_total ≠ core.num.Usize.MAX ↔
        2 * config.sockets.val * config.entries.val < Usize.max) ∧
      (need.payload_total ≠ core.num.Usize.MAX ↔
        2 * config.sockets.val * config.payload_bytes.val < Usize.max) := by
  unfold memory.layout
  simp only [CoreEffect.sat_mul_usize_eq, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, total_ne_max _ _, total_ne_max _ _⟩

/-- `queues_fit` answers `true` when every place below `n` holds a socket with
queues of the configured sizes. -/
private theorem queues_fit_of {config : memory.Config} {need : memory.Layout} {rows : R} {n : Usize}
    (laid : memory.layout config = ok need)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n)
    (populated : ∀ (i : Usize), i.val < n.val →
      ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock))
    (queues : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
      ∃ o, QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock config.entries.val config.payload_bytes.val (Usize.max / 2) o) :
    memory.queues_fit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.fictionet_corelayerRowsSelf_RowsSocketInst rows need = ok true := by
  obtain ⟨_, laid', _, entriesEq, payloadEq, _, _⟩ := layout_ok config
  obtain rfl := Library.ok_inj (laid.symm.trans laid')
  obtain ⟨half, halves, halfVal⟩ := half_max
  unfold memory.queues_fit
  rw [halves, bind_ok, count, bind_ok]
  refine queues_fit_loop_of _ _ _ rows need half n populated
    (fun i sock inside read => ?_) n.val 0#usize (by simp)
  rw [entriesEq, payloadEq, halfVal]
  exact queues i sock inside read

private theorem min_receive : MIN_RECEIVE_BUFFER.val = Udp.Host.minReceiveBuffer false := by
  unfold MIN_RECEIVE_BUFFER; rfl

/-- A layer `Udp::new` built was built on arguments it takes, and is in the
state it starts in. -/
theorem new_start {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD}
    {s : Udp X M P R AD} (start : Udp.new mem config host arenas = ok (some s)) :
    ∃ b ad n, NewAccepts mem config host arenas b ad n ∧ NewState mem config host arenas b ad n s := by
  unfold Udp.new at start
  split at start; · simp at start
  rename_i sizes
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at sizes
  obtain ⟨g4, group, start⟩ := bind_eq_ok start
  split at start; · simp at start
  rename_i not4
  obtain ⟨g6, group', start⟩ := bind_eq_ok start
  split at start; · simp at start
  rename_i not6
  obtain ⟨groups, anyGroup, start⟩ := bind_eq_ok start
  obtain ⟨anyIp, readsAny, start⟩ := bind_eq_ok start
  split at start; · simp at start
  rename_i neither
  obtain ⟨need, laid, start⟩ := bind_eq_ok start
  split at start; · simp at start
  rename_i totals
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at totals
  obtain ⟨n, count, start⟩ := bind_eq_ok start
  split at start; · simp at start
  rename_i enough
  obtain ⟨fits, fit, start⟩ := bind_eq_ok start
  split at start
  swap; · simp at start
  rename_i good
  subst good
  obtain ⟨rows', cleared, start⟩ := bind_eq_ok start
  obtain ⟨source, picked, start⟩ := bind_eq_ok start
  obtain ⟨mode, configured, start⟩ := bind_eq_ok start
  obtain rfl := Option.some.inj (Library.ok_inj start)
  obtain ⟨v4, v6, reads4, reads6⟩ := UdpEffect.any_group_ok anyGroup
  have reads : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses
      { v4 := v4, v6 := v6, any_ip := anyIp } := ⟨reads4, reads6, readsAny⟩
  obtain rfl := Library.ok_inj ((UdpEffect.any_group_eq reads).symm.trans anyGroup)
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at neither
  obtain ⟨b, capability, rfl⟩ := (UdpEffect.bootstrap_mode_configured_iff mem mode).1 configured
  obtain rfl := Library.ok_inj ((UdpEffect.source4_of_eq reads host.source4).symm.trans picked)
  obtain ⟨_, laid', rowsEq, entriesEq, payloadEq, entriesTotal, payloadTotal⟩ := layout_ok config
  obtain rfl := Library.ok_inj (laid.symm.trans laid')
  obtain ⟨half, halves, halfVal⟩ := half_max
  unfold memory.queues_fit at fit
  rw [halves, bind_ok, count, bind_ok] at fit
  refine ⟨b, _, n,
    { entries := sizes.1
      payload := by
        have := sizes.2
        rw [← min_receive]
        exact Nat.le_of_not_lt this
      entries_total := entriesTotal.mp totals.1, payload_total := payloadTotal.mp totals.2
      source4 := fun some_ => ?_, source6 := fun some_ => ?_
      addresses := reads, no_group := neither.1, any_ip := neither.2, count := count
      sockets := by rw [← rowsEq]; exact Nat.le_of_not_lt enough
      populated := fun i inside => ?_,
      queues := fun i sock inside read => ?_, mode := capability },
    { fields := rfl, rows := fun laws => ?_ }⟩
  · rw [group]
    cases g4 with
    | false => rfl
    | true => exact (not4 (by simp [some_])).elim
  · rw [group']
    cases g6 with
    | false => rfl
    | true => exact (not6 (by simp [some_])).elim
  · obtain ⟨sock, _, hrow, _⟩ := queues_fit_loop_spec _ _ _ arenas.rows need half n n.val 0#usize
      (by simp) (by simp) fit i (by simp) inside
    exact ⟨sock, hrow⟩
  · obtain ⟨sock', o, hrow, hfit⟩ := queues_fit_loop_spec _ _ _ arenas.rows need half n n.val 0#usize
      (by simp) (by simp) fit i (by simp) inside
    obtain rfl := Option.some.inj (Library.ok_inj (hrow.symm.trans read))
    rw [entriesEq, payloadEq, halfVal] at hfit
    exact ⟨o, hfit⟩
  · obtain ⟨rows'', out⟩ := new_loop_spec mem laws n n.val 0#usize arenas.rows (by simp) (by simp) count
    obtain rfl := Library.ok_inj (out.loop.symm.trans cleared)
    exact ⟨out.row_count, out.slots, out.kept, fun i inside => out.after i (by simp) inside⟩

/-- `Udp::new` builds a layer on every argument it takes. -/
theorem new_answers {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD}
    {b : Bootstrap} {ad : UdpEffect.AddressLists} {n : Usize}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (takes : NewAccepts mem config host arenas b ad n) :
    ∃ s, Udp.new mem config host arenas = ok (some s) := by
  obtain ⟨g4, group, _⟩ := group4_spec host.source4
  obtain ⟨g6, group', _⟩ := group6_spec host.source6
  have sizes : ((config.entries = 0#usize) || (config.payload_bytes < MIN_RECEIVE_BUFFER)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    refine ⟨takes.entries, fun less => ?_⟩
    have : config.payload_bytes.val < MIN_RECEIVE_BUFFER.val := less
    rw [min_receive] at this
    exact Nat.not_lt.mpr takes.payload this
  have not4 : ((host.source4 != 0#u32) && g4) = false := by
    by_cases zero : host.source4 = 0#u32
    · simp [zero]
    · obtain rfl := Library.ok_inj (group.symm.trans (takes.source4 zero)); simp
  have not6 : ((host.source6 != 0#u128) && g6) = false := by
    by_cases zero : host.source6 = 0#u128
    · simp [zero]
    · obtain rfl := Library.ok_inj (group'.symm.trans (takes.source6 zero)); simp
  obtain ⟨need, laid, rowsEq, _, _, entriesTotal, payloadTotal⟩ := layout_ok config
  have totals : ((need.entries_total = core.num.Usize.MAX) || (need.payload_total = core.num.Usize.MAX)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    exact ⟨entriesTotal.mpr takes.entries_total, payloadTotal.mpr takes.payload_total⟩
  have enough : ¬ n < need.rows := by
    rw [rowsEq]; exact Nat.not_lt.mpr takes.sockets
  have fit := queues_fit_of mem laid takes.count takes.populated takes.queues
  obtain ⟨rows', out⟩ := new_loop_spec mem laws n n.val 0#usize arenas.rows (by simp) (by simp) takes.count
  unfold Udp.new
  simp only [sizes, group, not4, group', not6, UdpEffect.any_group_eq takes.addresses, takes.addresses.any_ip,
    takes.no_group, takes.any_ip, laid, totals, takes.count, enough, fit, out.loop,
    UdpEffect.source4_of_eq takes.addresses, (UdpEffect.bootstrap_mode_configured_iff mem _).2 ⟨b, takes.mode, rfl⟩,
    bind_ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `Udp::new` answers, with a layer or with `None`, on addresses and queues that can be read. -/
theorem new_returns {config : memory.Config} (host : memory.HostConfig) {arenas : memory.Arenas X M P R AD}
    {b : Bootstrap} {ad : UdpEffect.AddressLists} {n : Usize}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (addresses : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses ad)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n)
    (slices : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
      ∃ rxm rxp txm txp, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.rx.meta = ok rxm ∧
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.rx.payload = ok rxp ∧
        mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.tx.meta = ok txm ∧
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.tx.payload = ok txp)
    (mode : mem.BOOTSTRAP = ok b) :
    ∃ made, Udp.new mem config host arenas = ok made := by
  obtain ⟨_, group, _⟩ := group4_spec host.source4
  obtain ⟨_, group', _⟩ := group6_spec host.source6
  unfold Udp.new
  split
  · exact ⟨_, rfl⟩
  rename_i sizes
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at sizes
  rw [group, bind_ok]
  split
  · exact ⟨_, rfl⟩
  rw [group', bind_ok]
  split
  · exact ⟨_, rfl⟩
  rw [UdpEffect.any_group_eq addresses, bind_ok, addresses.any_ip, bind_ok]
  split
  · exact ⟨_, rfl⟩
  obtain ⟨need, laid, _⟩ := layout_ok config
  rw [laid, bind_ok]
  split
  · exact ⟨_, rfl⟩
  rw [count, bind_ok]
  split
  · exact ⟨_, rfl⟩
  obtain ⟨half, halves, _⟩ := half_max
  obtain ⟨fits, fit⟩ := queues_fit_loop_returns _ _ _ arenas.rows need half n
    (fun i => let ⟨o, _, access⟩ := laws.law.agree arenas.rows i; ⟨o, access.row⟩) slices n.val 0#usize (by simp)
  have fit : memory.queues_fit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows need = ok fits := by
    unfold memory.queues_fit
    rw [halves, bind_ok, count, bind_ok]
    exact fit
  rw [fit, bind_ok]
  cases fits with
  | false => exact ⟨_, rfl⟩
  | true =>
  obtain ⟨rows', out⟩ := new_loop_spec mem laws n n.val 0#usize arenas.rows (by simp) (by simp) count
  rw [ite_eq_left rfl, out.loop, bind_ok,
    UdpEffect.source4_of_eq addresses, bind_ok, (UdpEffect.bootstrap_mode_configured_iff mem _).2 ⟨b, mode, rfl⟩,
    bind_ok]
  exact ⟨_, rfl⟩

/-- Successful construction reads and records the memory's bootstrap capability. -/
theorem new_configures_bootstrap
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) (start : Udp.new mem config host arenas = ok (some s₀)) :
    mem.BOOTSTRAP = ok s₀.bootstrap.mode := by
  obtain ⟨b, _, _, takes, state⟩ := new_start mem start
  rw [state.fields]
  exact takes.mode

end UdpLayerSim
