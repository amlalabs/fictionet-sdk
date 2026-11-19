import IpRustEngine
import IpRustValid
import IpRustSettings
import IpRustStep
import IpRustQueries
import IpRustProbe
import IpRustSizes
import IpRustReroute
import IpRustRedirectStep
import IpRustPortUnreachable
import IpRustTickStep
import IpSpecDone
import IpSatisfiable

/-! # The closing theorem of the translated IP engine

This file proves that the translated engine, wrapped as `engineOf`, meets
`IpSpec.Interface.Obligations` once every message has its step theorem
(`obligations_of_steps`). It also builds `Steps` from the fourteen proved
step theorems and the five still open: send, packet4, packet6, probe and
emitIcmp (`steps_of_open`).

From `obligations_of_steps` follow the engine theorems, each for every
faithful caller and every Rust configuration: `obligations_of_open` (the two
together, with the spec's model codec and IPsec service), `refines_of_steps`
(the engine spec's `RequiredRefinement`), `storage_bound_of_steps` (the
memory bound on the Rust state) and `no_deadlock_of_steps`. Every theorem of
`IpSpecDone` and of the contract modules that takes `Obligations` applies to
`engineOf` through them. Each holds as soon as the five open step theorems
do. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

variable {B : Type} (bytes : B → List U8)

/-- `step` on an IPv4 packet, from the step theorem of `packet4`. `Ip::step`
refuses a packet, with the engine as it was, when the delivery serial is at
its last value; that state is outside `Limits`. Below it `step` is `packet4`,
which takes every packet. -/
theorem packet4_of_guard {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (packet4 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (link : types.LinkCast),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive.Ip.packet4 inst s b link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes b)) (linkCast link)) s')
    (b : B) (link : types.LinkCast) :
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Packet4 b link)
      (.packet4 (octets (bytes b)) (linkCast link)) := by
  intro s m rel kept
  have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  by_cases last : s.next_serial = core.num.U64.MAX
  · refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · simp only [engine.Ip.step, last, ↓reduceIte]
    · simp only [taken, Bool.false_eq_true, ↓reduceIte, true_and]
      intro lim
      have serial := lim.serial
      rw [last, maxv] at serial
      omega
  · have serial : s.next_serial.val + 1 < 2 ^ 64 := by
      have ne : s.next_serial.val ≠ core.num.U64.MAX.val :=
        fun e => last (UScalar.eq_of_val_eq e)
      have bound : s.next_serial.val < 2 ^ 64 := by scalar_tac
      rw [maxv] at ne
      omega
    obtain ⟨s', run, low⟩ := packet4 s m rel kept b link serial
    refine ⟨true, s', ?_, low.within (Limits s)⟩
    simp only [engine.Ip.step, last, ↓reduceIte]
    exact run

/-- `step` on an IPv6 packet, from the step theorem of `packet6`; as
`packet4_of_guard`. -/
theorem packet6_of_guard {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (packet6 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (group : Bool),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
        LowerStep bytes s m (.packet6 (octets (bytes b)) group) s')
    (b : B) (group : Bool) :
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Packet6 b group)
      (.packet6 (octets (bytes b)) group) := by
  intro s m rel kept
  have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  by_cases last : s.next_serial = core.num.U64.MAX
  · refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · simp only [engine.Ip.step, last, ↓reduceIte]
    · simp only [taken, Bool.false_eq_true, ↓reduceIte, true_and]
      intro lim
      have serial := lim.serial
      rw [last, maxv] at serial
      omega
  · have serial : s.next_serial.val + 1 < 2 ^ 64 := by
      have ne : s.next_serial.val ≠ core.num.U64.MAX.val :=
        fun e => last (UScalar.eq_of_val_eq e)
      have bound : s.next_serial.val < 2 ^ 64 := by scalar_tac
      rw [maxv] at ne
      omega
    obtain ⟨s', run, low⟩ := packet6 s m rel kept b group serial
    refine ⟨true, s', ?_, low.within (Limits s)⟩
    simp only [engine.Ip.step, last, ↓reduceIte]
    exact run

/-- `Steps` from the five step theorems still open (`send`, `packet4`,
`packet6`, `probe`, `emitIcmp`). The other fourteen fields are the proved
step theorems. -/
theorem steps_of_open {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (packet4 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (link : types.LinkCast),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive.Ip.packet4 inst s b link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes b)) (linkCast link)) s')
    (packet6 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (group : Bool),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
        LowerStep bytes s m (.packet6 (octets (bytes b)) group) s')
    (send : ∀ r : engine.Send B,
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Send r) (.send (send bytes r)))
    (probe : ∀ (r : engine.Send B) (mtu : U32),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Probe r mtu)
        (.probe (IpRust.send bytes r) mtu.val))
    (emitIcmp : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m →
      ∃ r s', fictionet_engine_ip.send.Ip.emit_icmp inst s = ok (r, s') ∧
        Within bytes (Limits s) s m .emitIcmp r s') :
    Steps bytes inst (Q := Q) (S := S) (F := F) (H := H) := by
  refine {
    packet4 := packet4_of_guard bytes packet4, packet6 := packet6_of_guard bytes packet6,
    send := send, probe := probe,
    portUnreachable6 := port_unreachable6_refines bytes laws, emitIcmp := emitIcmp,
    takeReceived := take_received_refines bytes laws,
    takeTransmitted := take_transmitted_refines bytes,
    portUnreachable4 := port_unreachable4_refines bytes laws,
    releaseDelivery := ?_, linkFailure := ?_, tick := ?_, redirect := ?_,
    setTtl := ?_, setHopLimit := ?_, maxSizes := ?_, probeSucceeded := ?_,
    sourceFor := ?_, advise := ?_ }
  · intro f s m rel _
    obtain ⟨r, s', run, low, _⟩ := link_failure_refines bytes inst s m rel f
    exact ⟨r, s', by rw [step_link_failure]; exact run, low.within (Limits s)⟩
  · intro now s m rel _
    obtain ⟨r, s', run, up⟩ := tick_refines bytes laws s m rel now
    exact ⟨r, s', by rw [step_tick]; exact run, up.within (Limits s)⟩
  · intro sender destination tos gateway s m rel _
    obtain ⟨r, s', run, up⟩ := redirect_refines bytes inst s m rel sender destination tos gateway
    exact ⟨r, s', by rw [step_redirect]; exact run, up.within (Limits s)⟩
  · intro v s m rel _
    obtain ⟨r, s', run, up⟩ := set_ttl_refines bytes inst s m rel v
    exact ⟨r, s', by rw [step_set_ttl]; exact run, up.within (Limits s)⟩
  · intro v s m rel _
    obtain ⟨r, s', run, up⟩ := set_hop_limit_refines bytes inst s m rel v
    exact ⟨r, s', by rw [step_set_hop_limit]; exact run, up.within (Limits s)⟩
  · constructor
    · intro src dst tos s m rel _
      obtain ⟨r, s', run, up⟩ := max_sizes4_refines inst bytes s m rel src dst tos
      exact ⟨r, s', by rw [step_max_sizes4]; exact run, up.within (Limits s)⟩
    · intro src dst tos s m rel _
      obtain ⟨r, s', run, up⟩ := max_sizes6_refines inst bytes s m rel src dst tos
      exact ⟨r, s', by rw [step_max_sizes6]; exact run, up.within (Limits s)⟩
  · intro src dst tos mtu s m rel _
    obtain ⟨r, s', run, up⟩ := probe_succeeded_refines inst bytes s m rel src dst tos mtu
    exact ⟨r, s', by rw [step_probe_succeeded]; exact run, up.within (Limits s)⟩
  · constructor
    · intro remote tos s m rel _
      obtain ⟨r, s', run, up⟩ := source_for4_refines bytes inst s m rel remote tos
      exact ⟨r, s', by rw [step_source_for4]; exact run, up.within (Limits s)⟩
    · intro remote tos s m rel _
      obtain ⟨r, s', run, up⟩ := source_for6_refines bytes inst s m rel remote tos
      exact ⟨r, s', by rw [step_source_for6]; exact run, up.within (Limits s)⟩
  · intro positive loc remote tos s m rel _
    obtain ⟨r, s', run, up⟩ := advise_refines bytes inst s m rel positive loc remote tos
    exact ⟨r, s', by rw [step_advise]; exact run, up.within (Limits s)⟩
  · intro s m rel handle
    rw [step_release]
    exact release_refines bytes s m rel handle

/-- What every reachable state of `engineOf` satisfies: it was built from
`c`, its Rust state is related to the spec machine it carries, and that
machine is `Kept`. -/
def Inv {Q S F H : Usize} (c : config.Config) (st : engine.Ip B Q S F H × IpSpec.Machine) : Prop :=
  st.1.config = c ∧ Rel bytes st.1 st.2 ∧ IpSpec.Kept (conf c Q S F H) st.2

private theorem reads_eq {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {h : engine.Handle} {d : IpSpec.Delivery} {row : Nat} {e : engine.Delivery B}
    (reads : Reads bytes s h d) (names : Names s h row)
    (item : s.delivered.items.val[row]? = some (some e)) : delivery bytes e = d := by
  obtain ⟨row', e', names', item', view⟩ := reads
  have same : row' = row := names'.2.1.trans names.2.1.symm
  subst row'
  rw [item] at item'
  cases Option.some.inj (Option.some.inj item')
  exact view

private theorem delivery_handle {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {k : Nat} {d : IpSpec.Delivery}
    (atDelivery : m.delivered[k]? = some d) :
    ∃ h row, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
      Names s h row ∧ Reads bytes s h d := by
  obtain ⟨xs, chain, view, _⟩ := rel.delivered.2
  rw [view, List.getElem?_map] at atDelivery
  have hk : k < xs.length := by
    by_contra bad
    rw [List.getElem?_eq_none (by omega)] at atDelivery
    cases atDelivery
  obtain ⟨row, atRow, item⟩ := chain.items k hk
  have mem := List.mem_of_getElem? atRow
  have below : row < Q.val := by
    have := rel.delivered.1.below row (by simpa using mem)
    have := rel.delivered.1.fresh
    omega
  let r : Usize := UScalar.ofNatCore row (by scalar_tac)
  have rv : r.val = row := UScalar.ofNatCore_val_eq _
  let h : engine.Handle := ⟨r, s.serials.val.getD row 0#u64⟩
  have names : Names s h row := ⟨mem, rv.symm, rfl⟩
  refine ⟨h, row, atRow, names, row, xs[k], names, item, ?_⟩
  simpa [List.getElem?_eq_getElem hk] using atDelivery

private theorem handle_position {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {h : engine.Handle} {i j row row' : Nat}
    (atRow : (rowsOf s.delivered s.delivered_chain)[i]? = some row)
    (names : Names s h row)
    (atRow' : (rowsOf s.delivered s.delivered_chain)[j]? = some row')
    (names' : Names s h row') : i = j := by
  have same : row' = row := names'.2.1.trans names.2.1.symm
  subst row'
  exact nodup_get (by simpa using rel.delivered.1.disjoint) atRow atRow'

private theorem lowered_sound {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    {st after : engine.Ip B Q S F H × IpSpec.Machine} {msg : IpSpec.Message}
    (rel : Rel bytes st.1 st.2) (kept : IpSpec.Kept (conf st.1.config Q S F H) st.2)
    (stepped : stepLowered bytes inst lower st msg = some after) :
    after.1.config = st.1.config ∧
      IpSpec.Admitted (conf st.1.config Q S F H) st.2 msg after.2 ∧ Rel bytes after.1 after.2 := by
  unfold stepLowered at stepped
  cases hx : lower msg with
  | none => simp [hx] at stepped
  | some x =>
    obtain ⟨r, s', run, cfg, _, out⟩ :=
      Steps.labelled bytes inst steps x msg (faithful msg x hx) st.1 st.2 rel kept
    simp only [hx, run, ret_ok] at stepped
    split at stepped
    · rename_i yes
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec (by simpa [yes] using out)⟩
    · cases stepped

private theorem lowered_progress {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    {st : engine.Ip B Q S F H × IpSpec.Machine} {msg : IpSpec.Message}
    (rel : Rel bytes st.1 st.2) (kept : IpSpec.Kept (conf st.1.config Q S F H) st.2)
    (takes : Limits st.1 ∧ ∃ x, lower msg = some x)
    (enabled : ∃ after, IpSpec.Admitted (conf st.1.config Q S F H) st.2 msg after) :
    ∃ after, stepLowered bytes inst lower st msg = some after := by
  obtain ⟨lim, x, hx⟩ := takes
  obtain ⟨r, s', run, _, _, out⟩ :=
    Steps.labelled bytes inst steps x msg (faithful msg x hx) st.1 st.2 rel kept
  have yes : taken x r = true := by
    by_contra no
    exact (by simpa [no] using out : s' = st.1 ∧ (Limits st.1 → ¬ ∃ after,
      IpSpec.Admitted (conf st.1.config Q S F H) st.2 msg after)).2 lim enabled
  exact ⟨_, by simp only [stepLowered, hx, run, ret_ok, yes, ↓reduceIte]; rfl⟩

/-- A step `stepOn` takes is an admitted spec step to a related state, with
the configuration kept. -/
theorem stepOn_sound {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    {st after : engine.Ip B Q S F H × IpSpec.Machine} {msg : IpSpec.Message}
    (rel : Rel bytes st.1 st.2) (kept : IpSpec.Kept (conf st.1.config Q S F H) st.2)
    (stepped : stepOn bytes inst lower st msg = some after) :
    after.1.config = st.1.config ∧
      IpSpec.Admitted (conf st.1.config Q S F H) st.2 msg after.2 ∧ Rel bytes after.1 after.2 := by
  classical
  cases msg with
  | takeReceived =>
    obtain ⟨r, s', run, ⟨cfg, _, out⟩, _⟩ := steps.takeReceived st.1 st.2 rel
    simp only [stepOn, run, ret_ok] at stepped
    cases r with
    | none => cases stepped
    | some o =>
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec (by simpa using out)⟩
  | takeTransmitted =>
    obtain ⟨r, s', run, ⟨cfg, _, out⟩, _⟩ := steps.takeTransmitted st.1 st.2 rel
    simp only [stepOn, run, ret_ok] at stepped
    cases r with
    | none => cases stepped
    | some f =>
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec (by simpa using out)⟩
  | emitIcmp =>
    obtain ⟨r, s', run, cfg, _, out⟩ := steps.emitIcmp st.1 st.2 rel kept
    simp only [stepOn, run, ret_ok] at stepped
    cases r with
    | false => cases stepped
    | true =>
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec (by simpa using out)⟩
  | releaseDelivery d =>
    simp only [stepOn] at stepped
    split at stepped
    · rename_i h
      obtain ⟨reads, chosenRun⟩ := Classical.choose_spec h
      obtain ⟨r, s', run, cfg, _, out⟩ :=
        steps.releaseDelivery st.1 st.2 rel (Classical.choose h).1
      have same := Eq.mp ok.injEq (run.symm.trans chosenRun)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp only [↓reduceIte] at out
      obtain ⟨k, row, e, _, names, item, _, adm, related, _⟩ := out
      have view := reads_eq bytes reads names item
      have witness : ∃ m', IpSpec.Admitted (conf st.1.config Q S F H) st.2
          (.releaseDelivery d) m' ∧ Rel bytes (Classical.choose h).2 m' := by
        exact ⟨_, by simpa [view] using adm, related⟩
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec witness⟩
    · cases stepped
  | portUnreachable4 p link =>
    simp only [stepOn] at stepped
    split at stepped
    · rename_i h
      obtain ⟨valid, linkEq, ⟨d, reads, invoking⟩, chosenRun⟩ := Classical.choose_spec h
      obtain ⟨r, s', run, cfg, _, out⟩ :=
        steps.portUnreachable4 st.1 st.2 rel (Classical.choose h).1 (Classical.choose h).2.1
      have same := Eq.mp ok.injEq (run.symm.trans chosenRun)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp only [↓reduceIte] at out
      obtain ⟨k, row, e, t, _, names, item, atDelivery, via, adm, related, _⟩ := out
      have view := reads_eq bytes reads names item
      obtain ⟨d', _, context, drain⟩ := via
      have sameDelivery : d' = delivery bytes e := Option.some.inj (context.1.symm.trans atDelivery)
      subst d'
      have via : IpSpec.PortVia4 (conf st.1.config Q S F H) st.2 k p link t :=
        ⟨delivery bytes e, valid, ⟨context.1, context.2.1, by rw [view]; exact invoking⟩, drain⟩
      have witness : ∃ m', IpSpec.Admitted (conf st.1.config Q S F H) st.2
          (.portUnreachable4 p link) m' ∧ Rel bytes (Classical.choose h).2.2 m' :=
        ⟨t, .accept (IpSpec.transition_port4.mpr ⟨k, via⟩) (adm.fits rel.fits), related⟩
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec witness⟩
    · cases stepped
  | portUnreachable6 p group =>
    simp only [stepOn] at stepped
    split at stepped
    · rename_i h
      obtain ⟨valid, ⟨d, reads, invoking⟩, chosenRun⟩ := Classical.choose_spec h
      obtain ⟨r, s', run, cfg, _, out⟩ :=
        steps.portUnreachable6 st.1 st.2 rel kept (Classical.choose h).1 group
      have same := Eq.mp ok.injEq (run.symm.trans chosenRun)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp only [↓reduceIte] at out
      obtain ⟨k, row, e, t, _, names, item, atDelivery, via, adm, related, _⟩ := out
      have view := reads_eq bytes reads names item
      obtain ⟨d', _, context, drain⟩ := via
      have sameDelivery : d' = delivery bytes e := Option.some.inj (context.1.symm.trans atDelivery)
      subst d'
      have via : IpSpec.PortVia6 (conf st.1.config Q S F H) st.2 k p t :=
        ⟨delivery bytes e, valid, ⟨context.1, context.2.1, by rw [view]; exact invoking⟩, drain⟩
      have witness : ∃ m', IpSpec.Admitted (conf st.1.config Q S F H) st.2
          (.portUnreachable6 p group) m' ∧ Rel bytes (Classical.choose h).2 m' :=
        ⟨t, .accept (IpSpec.transition_port6.mpr ⟨k, via⟩) (adm.fits rel.fits), related⟩
      cases Option.some.inj stepped
      exact ⟨cfg, ghost_spec witness⟩
    · cases stepped
  | _ => exact lowered_sound bytes steps faithful rel kept stepped

/-- `stepOn` takes every message in the domain that the spec admits. -/
theorem stepOn_progress {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    {st : engine.Ip B Q S F H × IpSpec.Machine} {msg : IpSpec.Message}
    (rel : Rel bytes st.1 st.2) (kept : IpSpec.Kept (conf st.1.config Q S F H) st.2)
    (takes : takesOn lower st msg)
    (enabled : ∃ after, IpSpec.Admitted (conf st.1.config Q S F H) st.2 msg after) :
    ∃ after, stepOn bytes inst lower st msg = some after := by
  classical
  cases msg with
  | takeReceived =>
    obtain ⟨r, s', run, ⟨_, _, out⟩, _⟩ := steps.takeReceived st.1 st.2 rel
    cases r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
      exact False.elim (out.2 enabled)
    | some o => exact ⟨_, by simp only [stepOn, run, ret_ok]; rfl⟩
  | takeTransmitted =>
    obtain ⟨r, s', run, ⟨_, _, out⟩, _⟩ := steps.takeTransmitted st.1 st.2 rel
    cases r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
      exact False.elim (out.2 enabled)
    | some f => exact ⟨_, by simp only [stepOn, run, ret_ok]; rfl⟩
  | emitIcmp =>
    obtain ⟨r, s', run, _, _, out⟩ := steps.emitIcmp st.1 st.2 rel kept
    cases r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out
      exact False.elim (out.2 takes enabled)
    | true => exact ⟨_, by simp only [stepOn, run, ret_ok]; rfl⟩
  | releaseDelivery d =>
    obtain ⟨t, adm⟩ := enabled
    have transition := adm.upper (by simp [IpSpec.Message.lower])
    cases transition with
    | releaseDelivery _ k atDelivery =>
      obtain ⟨h, row, _, names, reads⟩ := delivery_handle bytes rel atDelivery
      obtain ⟨r, s', run, _, _, out⟩ := steps.releaseDelivery st.1 st.2 rel h
      have yes : r = true := by
        cases r with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at out
          exact False.elim (out.2 row names)
      have witness : ∃ q : engine.Handle × engine.Ip B Q S F H, Reads bytes st.1 q.1 d ∧
          engine.Ip.step inst st.1 (.ReleaseDelivery q.1) = ok (true, q.2) :=
        ⟨(h, s'), reads, by simpa [yes] using run⟩
      exact ⟨_, by simp only [stepOn, dite_eq_left witness]; rfl⟩
  | portUnreachable4 p link =>
    obtain ⟨t, adm⟩ := enabled
    obtain ⟨k, via, fits⟩ := IpSpec.admitted_port4 adm
    have viaCopy := via
    obtain ⟨d, valid, context, _⟩ := viaCopy
    obtain ⟨h, row, atRow, names, reads⟩ := delivery_handle bytes rel context.1
    have linkExists : ∃ l : types.LinkCast, linkCast l = link := by
      cases link with
      | unicast => exact ⟨.Unicast, rfl⟩
      | multicast => exact ⟨.Multicast, rfl⟩
      | broadcast => exact ⟨.Broadcast, rfl⟩
    obtain ⟨l, linkEq⟩ := linkExists
    obtain ⟨r, s', run, _, _, out⟩ := steps.portUnreachable4 st.1 st.2 rel h l
    have yes : r = true := by
      cases r with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out
        rcases out.2 with gone | ⟨k', row', e, atRow', names', _, _, no⟩
        · exact False.elim (gone row names)
        · have same := handle_position bytes rel atRow names atRow' names'
          subst k'
          exact False.elim (no ⟨p, t, by simpa [linkEq] using via, fits⟩)
    have witness : ∃ q : engine.Handle × types.LinkCast × engine.Ip B Q S F H,
        (IpSpec.WellFormed4 p ∧ IpSpec.Addressed4 (conf st.1.config Q S F H) p link) ∧
        linkCast q.2.1 = link ∧
        (∃ d, Reads bytes st.1 q.1 d ∧ d.invoking = IpSpec.datagram4 p) ∧
        engine.Ip.step inst st.1 (.PortUnreachable4 q.1 q.2.1) = ok (true, q.2.2) :=
      ⟨(h, l, s'), valid, linkEq, ⟨d, reads, context.2.2⟩, by simpa [yes] using run⟩
    exact ⟨_, by simp only [stepOn, dite_eq_left witness]; rfl⟩
  | portUnreachable6 p group =>
    obtain ⟨t, adm⟩ := enabled
    obtain ⟨k, via, fits⟩ := IpSpec.admitted_port6 adm
    have viaCopy := via
    obtain ⟨d, valid, context, _⟩ := viaCopy
    obtain ⟨h, row, atRow, names, reads⟩ := delivery_handle bytes rel context.1
    obtain ⟨r, s', run, _, _, out⟩ := steps.portUnreachable6 st.1 st.2 rel kept h group
    have yes : r = true := by
      cases r with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out
        rcases out.2 with gone | ⟨k', row', e, atRow', names', _, _, no⟩
        · exact False.elim (gone row names)
        · have same := handle_position bytes rel atRow names atRow' names'
          subst k'
          exact False.elim (no ⟨p, t, via, fits⟩)
    have witness : ∃ q : engine.Handle × engine.Ip B Q S F H,
        (IpSpec.WellFormed6 p ∧ IpSpec.Addressed6 (conf st.1.config Q S F H) p) ∧
        (∃ d, Reads bytes st.1 q.1 d ∧ d.invoking = p.take (40 + IpSpec.payloadLength6 p)) ∧
        engine.Ip.step inst st.1 (.PortUnreachable6 q.1 group) = ok (true, q.2) :=
      ⟨(h, s'), valid, ⟨d, reads, context.2.2⟩, by simpa [yes] using run⟩
    exact ⟨_, by simp only [stepOn, dite_eq_left witness]; rfl⟩
  | _ => exact lowered_progress bytes steps faithful rel kept takes enabled

private theorem kept_start (cfg : IpSpec.Config) (now : Nat) :
    IpSpec.Kept cfg (IpSpec.Interface.start cfg now) := IpSpec.Kept.start cfg now

private theorem newAt_spec {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {c : config.Config} {cfg : IpSpec.Config} {now : Nat}
    {st : engine.Ip B Q S F H × IpSpec.Machine}
    (created : newAt inst c cfg now = some st) :
    cfg = conf c Q S F H ∧ st.1.config = c ∧ IpSpec.Initial cfg st.2 ∧
      Rel bytes st.1 st.2 ∧ st.2 = IpSpec.Interface.start cfg now := by
  classical
  unfold newAt at created
  split at created
  · rename_i h
    obtain ⟨r, run, out⟩ := new_starts bytes inst Q S F H c (Classical.choose h.2)
    rw [run, ret_ok] at created
    cases r with
    | none => cases created
    | some s =>
      cases Option.some.inj created
      have clock := Classical.choose_spec h.2
      exact ⟨h.1, out.1, by simpa only [h.1, clock] using out.2.1,
        by simpa only [h.1, clock] using out.2.2, rfl⟩
  · cases created

include bytes in
private theorem newAt_exists {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {c : config.Config} {cfg : IpSpec.Config} {now : Nat}
    (valid : cfg.Valid)
    (supports : cfg = conf c Q S F H ∧ Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow)
    (clock : now < 2 ^ 64) :
    ∃ st : engine.Ip B Q S F H × IpSpec.Machine, newAt inst c cfg now = some st := by
  classical
  have time : ∃ t : U64, t.val = now :=
    ⟨U64.ofNatCore now clock, U64.ofNatCore_val_eq clock⟩
  have h := And.intro supports.1 time
  unfold newAt
  rw [dite_eq_left h]
  obtain ⟨r, run, out⟩ := new_starts bytes inst Q S F H c (Classical.choose h.2)
  rw [run, ret_ok]
  cases r with
  | none => exact False.elim (out ⟨by simpa only [supports.1] using valid, supports.2⟩)
  | some s => exact ⟨_, rfl⟩

theorem reachable_inv {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    (c : config.Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (security : IpSpec.Interface.Security) {cfg : IpSpec.Config}
    {st : engine.Ip B Q S F H × IpSpec.Machine}
    (reachable : (engineOf bytes inst c lower codec security).Reachable cfg st) :
    cfg = conf c Q S F H ∧ Inv bytes c st := by
  induction reachable with
  | initial now st _ created =>
    obtain ⟨cfgEq, configEq, _, rel, machineEq⟩ := newAt_spec bytes created
    exact ⟨cfgEq, configEq, rel, by rw [machineEq, ← cfgEq]; exact kept_start cfg now⟩
  | step st after msg _ stepped ih =>
    obtain ⟨cfgEq, configEq, rel, kept⟩ := ih
    have kept' : IpSpec.Kept (conf st.1.config Q S F H) st.2 := by
      simpa only [configEq] using kept
    obtain ⟨configAfter, adm, related⟩ := stepOn_sound bytes steps faithful rel kept' stepped
    refine ⟨cfgEq, configAfter.trans configEq, related, ?_⟩
    have next := IpSpec.Kept.admitted rel.valid rel.good kept' adm
    simpa only [configEq] using next

/-- The translated engine meets the spec's `Obligations`, given the step
theorem of each of the 19 messages (`Steps`), a faithful lowering, and the
contracts of the two components the IP engine does not contain (the codec
and the IPsec service). -/
theorem obligations_of_steps {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    (c : config.Config) {codec : FictionetSpec.Ip.Interface.Codec}
    {security : IpSpec.Interface.Security}
    (codecMeets : FictionetSpec.Ip.Interface.Obligations codec)
    (securityMeets : IpSpec.IpsecServiceContract security.crypto security.install
      security.receive security.send) :
    IpSpec.Interface.Obligations
      (engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c lower codec security) := by
  classical
  refine {
    initializes := ?_, initial := ?_, step_sound := ?_, step_progress := ?_,
    drains := ?_, capacity := ?_, peekReceived := ?_, peekTransmitted := ?_,
    pendingIcmp := ?_, codec := codecMeets, security := securityMeets }
  · intro cfg now valid supports clock
    exact newAt_exists bytes valid supports clock
  · intro cfg now st _ created
    obtain ⟨_, _, initial, _, same⟩ := newAt_spec bytes created
    exact ⟨initial, by change st.2.now = now; rw [same]; rfl⟩
  · intro cfg st msg after reachable stepped
    obtain ⟨cfgEq, configEq, rel, kept⟩ := reachable_inv bytes steps faithful c codec security reachable
    have kept' : IpSpec.Kept (conf st.1.config Q S F H) st.2 := by
      simpa only [configEq] using kept
    have sound := (stepOn_sound bytes steps faithful rel kept' stepped).2.1
    change IpSpec.Admitted cfg st.2 msg after.2
    simpa only [configEq, cfgEq] using sound
  · intro cfg st msg reachable takes enabled
    obtain ⟨cfgEq, configEq, rel, kept⟩ := reachable_inv bytes steps faithful c codec security reachable
    have kept' : IpSpec.Kept (conf st.1.config Q S F H) st.2 := by
      simpa only [configEq] using kept
    change (∃ after, IpSpec.Admitted cfg st.2 msg after) at enabled
    exact stepOn_progress bytes steps faithful rel kept' takes
      (by simpa only [configEq, cfgEq] using enabled)
  · intro cfg st reachable
    exact ⟨trivial, trivial⟩
  · intro cfg st reachable
    obtain ⟨cfgEq, configEq, rel, _⟩ := reachable_inv bytes steps faithful c codec security reachable
    change st.2.Fits cfg
    simpa only [configEq, cfgEq] using rel.fits
  · intro cfg st reachable
    obtain ⟨_, _, rel, _⟩ := reachable_inv bytes steps faithful c codec security reachable
    obtain ⟨r, s', run, up, head⟩ := steps.takeReceived st.1 st.2 rel
    change (match ret (engine.Ip.take_received inst st.1) with
      | some (some o, _) => some (output bytes o)
      | _ => none) = st.2.received.head?
    rw [run, ret_ok]
    cases r with
    | some o => exact (head o rfl).1.symm
    | none =>
      have out := up.2.2
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
      have empty : st.2.received = [] := by
        cases eq : st.2.received with
        | nil => rfl
        | cons o rest =>
          exact False.elim (out.2 ⟨_, IpSpec.takeReceived_admitted _ _ o rest eq rel.fits⟩)
      simp only [empty, List.head?_nil]
  · intro cfg st reachable
    obtain ⟨_, _, rel, _⟩ := reachable_inv bytes steps faithful c codec security reachable
    obtain ⟨r, s', run, up, head⟩ := steps.takeTransmitted st.1 st.2 rel
    change (match ret (engine.Ip.take_transmitted inst st.1) with
      | some (some f, _) => some (frame bytes f)
      | _ => none) = st.2.transmitted.head?
    rw [run, ret_ok]
    cases r with
    | some f => exact (head f rfl).symm
    | none =>
      have out := up.2.2
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
      have empty : st.2.transmitted = [] := by
        cases eq : st.2.transmitted with
        | nil => rfl
        | cons f rest =>
          exact False.elim (out.2 ⟨_, IpSpec.takeTransmitted_admitted _ _ f rest eq rel.fits⟩)
      simp only [empty, List.head?_nil]
  · intro cfg st reachable
    obtain ⟨_, _, rel, _⟩ := reachable_inv bytes steps faithful c codec security reachable
    obtain ⟨xs, held, view, _⟩ := rel.icmp
    change (if h : ∃ xs, DequeProofs.Holds st.1.icmp xs then
      (Classical.choose h).head?.map (outgoing bytes) else none) = st.2.icmpTransmitted.head?
    have h : ∃ xs, DequeProofs.Holds st.1.icmp xs := ⟨xs, held⟩
    rw [dite_eq_left h]
    have same := DequeProofs.holds_unique st.1.icmp (Classical.choose h) xs
      (Classical.choose_spec h) held
    rw [same, view, List.head?_map]

/-! ## The engine theorems, from the step theorems

Each theorem below is a consequence of `obligations_of_steps`, so it holds
once `Steps` does. -/

section Closing

variable {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}

/-- Every Rust message that reads as a spec message is what some faithful
caller hands the engine for that message, so `obligations_of_steps`, which
holds for every faithful caller, covers every such Rust message. -/
theorem faithful_single (x : engine.Message B) (msg : IpSpec.Message)
    (reads : label bytes x = some msg) :
    Faithful bytes (fun m => open Classical in if m = msg then some x else none) := by
  intro m y h
  by_cases same : m = msg
  · simp only [same, ↓reduceIte, Option.some.injEq] at h
    rw [same, ← h]
    exact reads
  · simp only [same, ↓reduceIte, reduceCtorEq] at h

/-- `steps_of_open` and `obligations_of_steps` together, with the spec's
model codec and model IPsec service (`IpSatisfiable`) as the two components
the IP engine does not contain: the translated engine meets `Obligations`
given the five step theorems still open. The theorems that read `e.codec`
then speak of the model codec. -/
theorem obligations_of_open {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (packet4 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (link : types.LinkCast),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive.Ip.packet4 inst s b link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes b)) (linkCast link)) s')
    (packet6 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (group : Bool),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
        LowerStep bytes s m (.packet6 (octets (bytes b)) group) s')
    (send : ∀ r : engine.Send B,
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Send r) (.send (send bytes r)))
    (probe : ∀ (r : engine.Send B) (mtu : U32),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Probe r mtu)
        (.probe (IpRust.send bytes r) mtu.val))
    (emitIcmp : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m →
      ∃ r s', fictionet_engine_ip.send.Ip.emit_icmp inst s = ok (r, s') ∧
        Within bytes (Limits s) s m .emitIcmp r s')
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    (c : config.Config) :
    IpSpec.Interface.Obligations
      (engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c lower IpSatisfiable.codec
        ⟨IpSatisfiable.crypto, IpSatisfiable.secInstall, IpSatisfiable.secReceive,
          IpSatisfiable.secSend⟩) :=
  obligations_of_steps bytes (steps_of_open bytes laws packet4 packet6 send probe emitIcmp)
    faithful c IpSatisfiable.codec_obligations IpSatisfiable.security_contract

/-- The closing theorem at the one lowering it is counted at, `lowerAll`:
the engine built from any Rust configuration `c` meets `Obligations`, and
its `takes` is "inside the run limits, and some Rust message reads as this
spec message" (`lowerAll_some`). Five hypotheses remain: the step theorems
of `packet4`, `packet6`, `send`, `probe` and `emitIcmp`. -/
theorem obligations {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (packet4 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (link : types.LinkCast),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive.Ip.packet4 inst s b link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes b)) (linkCast link)) s')
    (packet6 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (group : Bool),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
        LowerStep bytes s m (.packet6 (octets (bytes b)) group) s')
    (send : ∀ r : engine.Send B,
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Send r) (.send (send bytes r)))
    (probe : ∀ (r : engine.Send B) (mtu : U32),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Probe r mtu)
        (.probe (IpRust.send bytes r) mtu.val))
    (emitIcmp : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m →
      ∃ r s', fictionet_engine_ip.send.Ip.emit_icmp inst s = ok (r, s') ∧
        Within bytes (Limits s) s m .emitIcmp r s')
    (c : config.Config) :
    IpSpec.Interface.Obligations
      (engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c (lowerAll bytes)
        IpSatisfiable.codec
        ⟨IpSatisfiable.crypto, IpSatisfiable.secInstall, IpSatisfiable.secReceive,
          IpSatisfiable.secSend⟩) :=
  obligations_of_open bytes laws packet4 packet6 send probe emitIcmp (lowerAll_faithful bytes) c

/-- Refinement. For a valid configuration whose tables' row numbers fit a
handle, started at any 64-bit clock, the translated engine meets the engine
spec's `RequiredRefinement`: it has an initial state, every step it takes is
an admitted spec step to a reachable state, and it takes every message in
its domain that the spec admits. -/
theorem refines_of_steps (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    (c : config.Config) {codec : FictionetSpec.Ip.Interface.Codec}
    {security : IpSpec.Interface.Security}
    (codecMeets : FictionetSpec.Ip.Interface.Obligations codec)
    (securityMeets : IpSpec.IpsecServiceContract security.crypto security.install
      security.receive security.send)
    (valid : (conf c Q S F H).Valid)
    (rows : Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow) (now : Nat) (clock : now < 2 ^ 64) :
    IpSpec.RequiredRefinement (conf c Q S F H)
      (engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c lower codec security).step
      (engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c lower codec security).view
      ((engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c lower codec security).Reachable
        (conf c Q S F H))
      (engineOf bytes inst (Q := Q) (S := S) (F := F) (H := H) c lower codec security).takes
      security.crypto security.install security.receive security.send :=
  (obligations_of_steps bytes steps faithful c codecMeets securityMeets).refines
    (conf c Q S F H) valid ⟨rfl, rows⟩ now clock

/-- Check 1, the memory bound, on the Rust state. In every reachable state,
whatever sequence of inputs led to it, the engine's storage count is within
the configured budget, it is the spec machine's storage, and the spec
machine fits the budget and every table's rows. The Rust tables are fixed
arrays of `Q`, `S`, `F` and `H` rows. -/
theorem storage_bound_of_steps (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    (c : config.Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (security : IpSpec.Interface.Security) {cfg : IpSpec.Config}
    {st : engine.Ip B Q S F H × IpSpec.Machine}
    (reachable : (engineOf bytes inst c lower codec security).Reachable cfg st) :
    st.1.storage.val ≤ c.state_budget.val ∧ st.2.storage = st.1.storage.val ∧
      st.2.Fits (conf c Q S F H) := by
  obtain ⟨-, config, rel, -⟩ := reachable_inv bytes steps faithful c codec security reachable
  refine ⟨?_, rel.storage, ?_⟩
  · rw [← config]
    exact Rel.room bytes rel
  · rw [← config]
    exact rel.fits

/-- Check 4, no deadlock. From every reachable state the translated engine
makes progress: a tick to any later 64-bit time it can be handed is taken; a
non-empty receive queue hands over its head; a non-empty link queue hands
over its head; every link input it can be handed is taken, by the ordinary
rule or by the congestion drop. -/
theorem no_deadlock_of_steps (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {lower : IpSpec.Message → Option (engine.Message B)} (faithful : Faithful bytes lower)
    (c : config.Config) {codec : FictionetSpec.Ip.Interface.Codec}
    {security : IpSpec.Interface.Security}
    (codecMeets : FictionetSpec.Ip.Interface.Obligations codec)
    (securityMeets : IpSpec.IpsecServiceContract security.crypto security.install
      security.receive security.send)
    {cfg : IpSpec.Config} {st : engine.Ip B Q S F H × IpSpec.Machine}
    (reachable : (engineOf bytes inst c lower codec security).Reachable cfg st) :
    (∀ now, st.2.now ≤ now → takesOn lower st (.tick now) →
      ∃ after, stepOn bytes inst lower st (.tick now) = some after) ∧
    (st.2.received ≠ [] → ∃ output after,
      (engineOf bytes inst c lower codec security).receive st = some (output, after)) ∧
    (st.2.transmitted ≠ [] → ∃ frame after,
      (engineOf bytes inst c lower codec security).transmit st = some (frame, after)) ∧
    (∀ input : IpSpec.Interface.LinkInput, takesOn lower st input.message →
      ∃ after, (engineOf bytes inst c lower codec security).input st input = some after) :=
  (obligations_of_steps bytes steps faithful c codecMeets securityMeets).no_deadlock cfg reachable

end Closing

end IpRust

#print axioms IpRust.packet4_of_guard
#print axioms IpRust.packet6_of_guard
#print axioms IpRust.steps_of_open
#print axioms IpRust.stepOn_sound
#print axioms IpRust.stepOn_progress
#print axioms IpRust.reachable_inv
#print axioms IpRust.obligations_of_steps
#print axioms IpRust.faithful_single
#print axioms IpRust.obligations_of_open
#print axioms IpRust.obligations
#print axioms IpRust.refines_of_steps
#print axioms IpRust.storage_bound_of_steps
#print axioms IpRust.no_deadlock_of_steps
