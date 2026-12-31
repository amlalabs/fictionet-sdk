import UdpLayer.Effect.BootstrapModeConfigured
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Record.Build.BootstrapMode
import UdpLayer.Record.Build.Udp
import UdpLayer.Effect.SocketClose
import UdpLayer.Effect.AnyGroup
import UdpLayer.Effect.Source4Of
import UdpLayer.Lemmas.MemoryFits
import UdpLayer.Top.Form.WritesKeep

/-! # Constructor (`Udp::new`)

`new_start` and `new_answers` say what `Udp::new` takes and the state it starts
in, and that a refusal is an answer too; `new_loop_spec` states its loop,
`anyGroupOf_false` and `source4Of_spec` what its reads of the host's
addresses answer (`any_group`, `source4_of`), and `new_configures_bootstrap`
the bootstrap mode it sets. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => rw [bind_tc_ok] at h; exact ⟨a, rfl, h⟩
  | vis e k => rw [bind_tc_vis] at h; exact absurd h.symm ok_not_vis
  | div =>
    rw [bind_tc_div] at h
    exact absurd h.symm (by intro h'; have := congrArg Result.match h'; simp at this)

/-- What `Udp.new_loop` from `at'` leaves of the rows `rows`: the rows
`rows'` it answers, with the same count, the places before
`at'` unchanged, and each populated place from `at'` on a closed socket over
the same slices. -/
structure NewLoopOut (count : Usize) (rows : R) (at' : Usize) (rows' : R) : Prop where
  /-- The loop answers `rows'`. -/
  loop : Udp.new_loop mem count rows at' = ok rows'
  /-- The row count. -/
  row_count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows' = ok count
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
`count`, preserving the row count and every slice's backing buffer. -/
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
    refine ⟨rows, { loop := (by rw [Udp.new_loop]; simp [hlt]), row_count := hcnt, kept := fun _ _ => rfl, before := (fun _ _ => rfl), after := (fun i hi1 hi2 => by omega) }⟩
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
      obtain ⟨rows', hnl⟩ :=
        ih at1 (back (some sock1)) (by omega) (by omega) (by rw [hcnt1, hcnt])
      have hloop := hnl.loop
      have hpre := hnl.before
      have hpost := hnl.after
      refine ⟨rows', { hnl with loop := ?_, kept := fun part keep => (hnl.kept part keep).trans (keep _ _ _ _ _ hrm), before := (fun i hi => ?_), after := (fun i hi1 hi2 => ?_) }⟩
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

/-- What `Udp::new` takes: sources and held addresses that are no group address,
`any_ip` off; as many rows as configured; and in every place a socket whose
queues suit it. -/
structure NewAccepts (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas X M P R AD) (b : Bootstrap) (ad : UdpEffect.AddressLists) (n : Usize) :
    Prop where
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
  /-- Every place holds a socket whose queues suit it. -/
  queues : ∀ i : Usize, i.val < n.val → Suits mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows i
  /-- The memory's bootstrap capability. -/
  mode : mem.BOOTSTRAP = ok b

/-- The rows `Udp::new` starts with: those of the arenas, every socket closed. -/
structure NewRows (rows : R) (n : Usize) (rows' : R) : Prop where
  /-- The row count. -/
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows' = ok n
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
    (ephemeral_key := host.ephemeral_key) (bootstrap := UdpBuild.bootstrapMode b)
  /-- The rows. -/
  rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst → NewRows mem arenas.rows n s.rows

/-- A layer `Udp::new` built was built on arguments it takes, and is in the
state it starts in. -/
theorem new_start {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD}
    {s : Udp X M P R AD} (start : Udp.new mem config host arenas = ok (some s)) :
    ∃ b ad n, NewAccepts mem config host arenas b ad n ∧ NewState mem config host arenas b ad n s := by
  unfold Udp.new at start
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
  refine ⟨b, _, n,
    { source4 := fun some_ => ?_, source6 := fun some_ => ?_
      addresses := reads, no_group := neither.1, any_ip := neither.2, count := count
      sockets := Nat.le_of_not_lt enough, queues := queues_fit_true count fit, mode := capability },
    { fields := rfl, rows := fun laws => ?_ }⟩
  · rw [group]
    cases g4 with
    | false => rfl
    | true => exact (not4 (by simp [some_])).elim
  · rw [group']
    cases g6 with
    | false => rfl
    | true => exact (not6 (by simp [some_])).elim
  · obtain ⟨rows'', out⟩ := new_loop_spec mem laws n n.val 0#usize arenas.rows (by simp) (by simp) count
    obtain rfl := Library.ok_inj (out.loop.symm.trans cleared)
    exact ⟨out.row_count, out.kept, fun i inside => out.after i (by simp) inside⟩

/-- `Udp::new` answers on addresses and queues that can be read, and makes a host of every argument it takes. -/
theorem new_answers (config : memory.Config) (host : memory.HostConfig) {arenas : memory.Arenas X M P R AD}
    {b : Bootstrap} {ad : UdpEffect.AddressLists} {n : Usize}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (addresses : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses ad)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n)
    (slices : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
      ∃ o, ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.rx sock.tx o)
    (mode : mem.BOOTSTRAP = ok b) :
    ∃ made, Udp.new mem config host arenas = ok made ∧ (NewAccepts mem config host arenas b ad n → made.isSome) := by
  obtain ⟨g4, group, _⟩ := group4_spec host.source4
  obtain ⟨g6, group', _⟩ := group6_spec host.source6
  unfold Udp.new
  rw [group, bind_ok]
  split
  · next no => exact ⟨_, rfl, fun takes => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at no
      obtain rfl := Library.ok_inj (group.symm.trans (takes.source4 no.1))
      cases no.2⟩
  rw [group', bind_ok]
  split
  · next no => exact ⟨_, rfl, fun takes => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at no
      obtain rfl := Library.ok_inj (group'.symm.trans (takes.source6 no.1))
      cases no.2⟩
  rw [UdpEffect.any_group_eq addresses, bind_ok, addresses.any_ip, bind_ok]
  split
  · next no => exact ⟨_, rfl, fun takes => by simp [takes.no_group, takes.any_ip] at no⟩
  rw [count, bind_ok]
  split
  · next no => exact ⟨_, rfl, fun takes => absurd takes.sockets (Nat.not_le_of_lt no)⟩
  obtain ⟨fits, fit, all⟩ := queues_fit_returns (mutM := mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (mutP := mem.coreconvertAsMutSelf_PayloadSliceU8Inst) count
    (fun i => let ⟨o, _, access⟩ := laws.law.agree arenas.rows i; ⟨o, access.row⟩) slices
  rw [fit, bind_ok]
  cases fits with
  | false => exact ⟨_, rfl, fun takes => by cases all takes.queues⟩
  | true =>
  obtain ⟨rows', out⟩ := new_loop_spec mem laws n n.val 0#usize arenas.rows (by simp) (by simp) count
  rw [ite_eq_left rfl, out.loop, bind_ok,
    UdpEffect.source4_of_eq addresses, bind_ok, (UdpEffect.bootstrap_mode_configured_iff mem _).2 ⟨b, mode, rfl⟩,
    bind_ok]
  exact ⟨_, rfl, fun _ => rfl⟩

/-- A socket of the host `Udp::new` made is one it was given, closed over the same slices. -/
theorem NewState.row_was {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD}
    {b : Bootstrap} {ad : UdpEffect.AddressLists} {n : Usize} {s : Udp X M P R AD}
    (state : NewState mem config host arenas b ad n s) (takes : NewAccepts mem config host arenas b ad n)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {i : Usize} {sock : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) :
    ∃ old o, i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some old) ∧
      sock = { UdpQueue.closed old with waiting := 0#usize, tx := UdpQueue.cleared old.tx } ∧
      ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.rx old.tx o ∧
      o.Fit := by
  have rows := state.rows laws
  have inside : i.val < n.val := by
    by_contra outside
    cases Library.ok_inj (read.symm.trans (laws.past _ n i rows.count (Nat.le_of_not_lt outside)))
  obtain ⟨old, o, was, reads, fit⟩ := takes.queues i inside
  exact ⟨old, o, inside, was, Option.some.inj (Library.ok_inj (read.symm.trans ((rows.closed i inside).2 old was))),
    reads, fit⟩

/-- Successful construction reads and records the memory's bootstrap capability. -/
theorem new_configures_bootstrap
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) (start : Udp.new mem config host arenas = ok (some s₀)) :
    mem.BOOTSTRAP = ok s₀.bootstrap.mode := by
  obtain ⟨b, _, _, takes, state⟩ := new_start mem start
  rw [state.fields]
  exact takes.mode

end UdpLayerSim
