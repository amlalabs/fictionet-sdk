import UdpLayer.Step.BindRow
import UdpLayer.Record.Clause.Host
import UdpLayer.Top.Form.BindTold

/-! # The event a bind is

`BindStep`: a bind is one event of `rfc/udp` for the request. It is refused (`BindStep.refused`), or it binds the free
socket at a row: to the port asked for (`bind_named_step`), or to the one `rfc/udp`'s draw gives (`bind_drawn_step`).
`select_drawn` is what that draw gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop
open Machines Machines.Calls
open fictionet_interface_datagrams_with_ports (BindRequest)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The layer once an ephemeral port was drawn stands for the run that counts
the draw. -/
theorem drew_port_sim {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) :
    Sim mem c (drewPort s) { q with ephemeralBinds := q.ephemeralBinds + 1 } ups n := by
  have advanced : (core.num.U64.wrapping_add s.ephemeral_binds 1#u64).val =
      (q.ephemeralBinds + 1) % 2 ^ 64 := by
    have wraps : (core.num.U64.wrapping_add s.ephemeral_binds 1#u64).val =
        (s.ephemeral_binds.val + 1) % 2 ^ 64 := by
      rw [core.num.U64.wrapping_add_val_eq]
      have size : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
      rw [size]
      rfl
    rw [wraps, hs.ephemeral.2, Nat.mod_add_mod]
  refine sim_frame hs [.ephemeralBinds] [.ephemeralBinds] (by sim_same) (by sim_kept) ?_
  sim_rest
  case ephemeral => exact ⟨hs.ephemeral.1, advanced⟩

/-- What a bind is, answered with `x` in state `s'`: one event of `rfc/udp` for the request, `Sim` after it, and the
send queues it leaves (`BindQueues`). -/
def BindStep (facts : Udp.Host.Facts) (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken) (req : BindRequest) (out : Slice U8)
    (x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)) (s' : Udp X M P R AD) : Prop :=
  ∃ ev q', CallStep mem facts q (.bind (bindOf req)) x out c s' ups n ev q' ∧
    BindQueues mem c s s' q' (ups ++ [.answer (x, out)]) n g

variable {mem} {facts : Udp.Host.Facts} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
  {g : Nat → List Udp.Host.Taken} {req : BindRequest} {out : Slice U8}

/-- The event of a call to bind is that BIND with an answer. -/
theorem CallStep.bind_told (rules : LayerFactsOf c facts) {x} {s' : Udp X M P R AD} {ev q'}
    (call : CallStep mem facts q (.bind (bindOf req)) x out c s' ups n ev q') : ∃ slot reply, ev = bindTold c q req slot reply := by
  obtain ⟨factual, step, -, above, -⟩ := call
  cases ev with
  | step command result =>
    cases command <;> cases above
    obtain ⟨rfl, rfl, rfl, rfl⟩ := factual
    rw [rules.host_addresses, rules.ephemeral, rules.ephemeral_draw]
    have step := Udp.Host.runStep_step_iff.mp step
    cases result with
    | bind reply =>
      cases reply with
      | bound port => exact absurd rfl (step.not_bound port)
      | refused why => exact ⟨0, .refused why, rfl⟩
    | _ => exact (step.step : False).elim
  | bound _ _ _ _ _ port slot =>
    cases above
    obtain ⟨rfl, rfl, rfl, rfl⟩ := factual
    rw [rules.host_addresses, rules.ephemeral, rules.ephemeral_draw]
    exact ⟨slot, .bound port, rfl⟩
  | _ => cases above

/-- A bind that `rfc/udp` may refuse for `why`. -/
theorem BindStep.refused (rules : LayerFactsOf c facts) {s' : Udp X M P R AD}
    {told : fictionet_interface_datagrams_with_ports.BindRefusal} {why : Udp.Host.BindRefusal} {binds : Nat}
    (is : outcomeOf (.Refused told) = .refused why)
    (allowed : Udp.Host.BindRefusalAllowed (hostAddressesOf c) q.host.ports ephemeralFacts
      (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)) (bindOf req) (some q.sockets.places) why)
    (counted : binds = Udp.Host.nextEphemeralBinds q.ephemeralBinds (bindEvent c q req) (.bind (.refused why)))
    (rows : s'.rows = s.rows) (sim : Sim mem c s' { q with ephemeralBinds := binds } ups n) :
    BindStep mem facts c s q ups n g req out (some (.Bound (.Refused told) none)) s' :=
  ⟨.step (bindEvent c q req) (.bind (.refused why)), { q with ephemeralBinds := binds },
    { factual := ⟨rules.host_addresses.symm, rules.ephemeral.symm, by rw [rules.ephemeral_draw], rfl⟩
      step := Udp.Host.runStep_step_iff.mpr
        { send_error_room := nofun, unreachable := nofun, not_bound := nofun, step := ⟨allowed, rfl⟩
          sending := (Udp.Host.sending_after_eq_self (fun _ h => by cases h) _).symm, errors := rfl, ephemeral_binds := counted
          sockets := rfl }
      below := rfl, above := rfl, up := .cons (congrArg (Udp.Host.Up.result ∘ Udp.Host.Result.bind) is.symm) .nil
      down := rfl, sim := sim_ups sim fun _ => handlePort_append .. }, .inl rows⟩

/-- A bind of the socket at `F` to a port that no socket overlaps and `rfc/udp` allows. -/
private theorem BindStep.bound (rules : LayerFactsOf c facts)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {drawn : Udp X M P R AD} {binds : Nat}
    (sim : Sim mem c drawn { q with ephemeralBinds := binds } ups n) (rows : drawn.rows = s.rows)
    (view : RowsWithSends mem c s q ups n g) {F : Usize} (free : Free mem s.rows F) {port : U16} (named : port ≠ 0#u16)
    (apart : ∀ j : Usize, j.val < n.val →
      ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows { req with port } j)
    (held : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (remote : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true)
    (allowed : ((bindOf { req with port }).receivePort = (bindOf req).receivePort ∧ (bindOf req).port < 65536) ∨
      UdpClause.EphemeralBound ephemeralFacts (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req))
        q.host.ports (bindOf req) (bindOf { req with port }).receivePort)
    (counted : binds = Udp.Host.nextEphemeralBinds q.ephemeralBinds (bindEvent c q req)
      (.bind (.bound (bindOf { req with port }).receivePort))) :
    ∃ s', Returns (Udp.bind_row mem drawn F { req with port })
      (.Bound (UdpBuild.receivePort port (address := req.address) (remote := req.remote)), s')
      (BindStep mem facts c s q ups n g req out
        (some (.Bound (.Bound (UdpBuild.receivePort port (address := req.address) (remote := req.remote))) (some F))) s') := by
  obtain ⟨s', run, fresh, sim', queues⟩ := bind_row_sim mem hM laws sim (g := g)
    ⟨fun i sock inside read => row_congr (view.1 i sock inside (rows ▸ read)) rfl rfl, rows ▸ view.2⟩
    { req with port } out named (rows ▸ free) (rows ▸ apart)
  have slot := sim.sockets.free (rows ▸ free)
  exact ⟨s', run, .bound (hostAddressesOf c) ephemeralFacts _ (bindOf req) (some q.sockets.places)
      (bindOf { req with port }).receivePort F.val,
    { q with
      host := { q.host with ports := (bindOf { req with port }).receivePort :: q.host.ports }, ephemeralBinds := binds
      sockets := q.sockets.bind F.val (bindOf { req with port }).receivePort },
    { factual := ⟨rules.host_addresses.symm, rules.ephemeral.symm, by rw [rules.ephemeral_draw], rfl⟩
      step := Udp.Host.runStep_bound_iff.mpr
        { free := slot
          step := ⟨UdpClause.bound_iff.mpr { address_held := held, remote_ok := remote, fresh, port := allowed }, rfl⟩
          sending := rfl, errors := rfl, ephemeral_binds := counted, sockets := rfl }
      below := rfl, above := rfl, up := .cons rfl .nil, down := rfl, sim := sim' },
    by simpa only [BindQueues, rows] using queues⟩

/-- The port asked for. -/
theorem bind_named_step (rules : LayerFactsOf c facts)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (view : RowsWithSends mem c s q ups n g) {F : Usize} (free : Free mem s.rows F) (named : req.port ≠ 0#u16)
    (apart : ∀ j : Usize, j.val < n.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows req j)
    (held : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (remote : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
    ∃ s', Returns (Udp.bind_row mem s F req)
      (.Bound (UdpBuild.receivePort req.port (address := req.address) (remote := req.remote)), s')
      (BindStep mem facts c s q ups n g req out
        (some (.Bound (.Bound (UdpBuild.receivePort req.port (address := req.address) (remote := req.remote))) (some F))) s') := by
  have reqNamed : (bindOf req).port ≠ 0 := fun h => named (UScalar.eq_of_val_eq h)
  exact BindStep.bound rules hM laws (port := req.port) sim rfl view free named apart held remote
    (.inl ⟨rfl, by simp only [bindOf]; scalar_tac⟩) (by simp [Udp.Host.nextEphemeralBinds, reqNamed])

/-- What the draw for port zero gives: a port that no socket overlaps, or none when `rfc/udp`'s draw gives none. -/
theorem select_drawn (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (zero : req.port = 0#u16) :
    ∃ rand port, ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok rand ∧
      Udp.select_ephemeral mem (drewPort s) req.address req.remote rand = ok port ∧
      Udp.Host.EphemeralSelects ephemeralFacts
        (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)) q.host.ports (bindOf req)
        (port.map (·.val)) ∧
      ∀ p, port = some p → p ≠ 0#u16 ∧ ∀ j : Usize, j.val < n.val →
        ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows { req with port := p } j := by
  have reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i =>
    let ⟨o, _, access⟩ := laws.law.agree s.rows i; ⟨o, access.row⟩
  obtain ⟨rand, draw⟩ : ∃ r, ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok r := ⟨_, ephemeral_draw_eq _ _⟩
  obtain ⟨port, select, selects, chosen⟩ :=
    select_ephemeral_spec (X := X) mem (s := drewPort s) sim.count sim.ports reads req rand
  have unchanged : ({ (bindOf req) with port := 0 } : Udp.Host.BindRequest) = bindOf req := by simp [bindOf, zero]
  rw [unchanged, ← ephemeralDrawOf_eq c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) s.ephemeral_binds rand
    sim.ephemeral.2 (sim.ephemeral.1 ▸ draw)] at selects
  exact ⟨rand, port, draw, select, selects, fun p is => (chosen p is).2⟩

/-- No port is free for port zero. -/
theorem BindStep.no_port (rules : LayerFactsOf c facts) (sim : Sim mem c s q ups n) (zero : req.port = 0#u16)
    (none_ : Udp.Host.EphemeralSelects ephemeralFacts
      (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)) q.host.ports (bindOf req) none) :
    BindStep mem facts c s q ups n g req out (some (.Bound (.Refused .NoEphemeralPort) none)) (drewPort s) := by
  have reqZero : (bindOf req).port = 0 := by simp [bindOf, zero]
  exact .refused rules rfl ⟨reqZero, none_⟩ (by simp [Udp.Host.nextEphemeralBinds, reqZero]) rfl (drew_port_sim mem sim)

/-- The port drawn for port zero. -/
theorem bind_drawn_step (rules : LayerFactsOf c facts)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (view : RowsWithSends mem c s q ups n g) {F : Usize} (free : Free mem s.rows F) (zero : req.port = 0#u16)
    {port : U16} (named : port ≠ 0#u16)
    (apart : ∀ j : Usize, j.val < n.val →
      ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows { req with port } j)
    (selects : Udp.Host.EphemeralSelects ephemeralFacts
      (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)) q.host.ports (bindOf req) (some port.val))
    (held : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (remote : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
    ∃ s', Returns (Udp.bind_row mem (drewPort s) F { req with port })
      (.Bound (UdpBuild.receivePort port (address := req.address) (remote := req.remote)), s')
      (BindStep mem facts c s q ups n g req out
        (some (.Bound (.Bound (UdpBuild.receivePort port (address := req.address) (remote := req.remote))) (some F))) s') := by
  have reqZero : (bindOf req).port = 0 := by simp [bindOf, zero]
  exact BindStep.bound rules hM laws (drew_port_sim mem sim) rfl view free named apart held remote
    (.inr { zero := reqZero, selected := ⟨port.val, rfl, selects⟩ }) (by simp [Udp.Host.nextEphemeralBinds, reqZero])

end UdpLayerSim
