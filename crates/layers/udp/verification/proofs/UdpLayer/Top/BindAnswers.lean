import UdpLayer.Inv.CallRel
import UdpLayer.Step.BindAt

/-! # What a bind on a named socket answers, and why

The host's addresses and the overlap of two receive ports are the rules' own (`hostAddressesOf`,
`Udp.Host.ReceivePort.Overlaps`). A live socket is a row with a port. When several reasons hold, the answer is the first
in the order of `BindRefusedFor`: each reason says that the ones before it do not hold. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls
open Udp.Host (Facts Run)
open fictionet_interface_datagrams_with_ports (BindRequest BindRefusal BindOutcome ReceivePort)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The ends asked for can be those of a receive port of this host: an address of the host, a remote port that is not
zero, and both addresses of one IP version. -/
structure BindSuits (c : Cfg) (req : BindRequest) : Prop where
  remote : ∀ ra rp, req.remote = some (ra, rp) → rp ≠ 0#u16
  held : ∀ a, req.address = some a → toAddress a ∈ hostAddressesOf c
  family : ∀ a ra rp, req.address = some a → req.remote = some (ra, rp) →
    (toAddress a).sameFamily (toAddress ra) = true

/-- A live socket has a receive port that overlaps the one `req` asks for on `port`. -/
def PortHeld (rows : R) (req : BindRequest) (port : U16) : Prop :=
  ∃ row, Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst rows { req with port } row

/-- The socket at the row `at_` has no port, and it has memory for the datagrams it receives: places for them, or octets.
Its send queue has as many octets (`sizes_in_force`). -/
def CanBind (rows : R) (at_ : Usize) : Prop :=
  ∃ socket, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows at_ = ok (some socket) ∧ socket.port = 0#u16 ∧
    ∃ places octets, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref socket.rx.meta = ok places ∧
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref socket.rx.payload = ok octets ∧
      (places.length ≠ 0 ∨ octets.length ≠ 0)

/-- The one condition of each refusal of a bind of the socket at `at_`. `PortRange` has none: a port is 16 bits. -/
inductive BindRefusedFor (c : Cfg) (rows : R) (at_ : Usize) (req : BindRequest) : BindRefusal → Prop
  | portZero {ra} (remote : req.remote = some (ra, 0#u16)) : BindRefusedFor c rows at_ req .PortZero
  | notLocal {a} (remote : ∀ ra rp, req.remote = some (ra, rp) → rp ≠ 0#u16) (address : req.address = some a)
      (foreign : toAddress a ∉ hostAddressesOf c) : BindRefusedFor c rows at_ req .NotLocal
  | familyMismatch {a ra rp} (address : req.address = some a) (held : toAddress a ∈ hostAddressesOf c)
      (remote : req.remote = some (ra, rp)) (named : rp ≠ 0#u16)
      (differ : (toAddress a).sameFamily (toAddress ra) = false) : BindRefusedFor c rows at_ req .FamilyMismatch
  /-- There is no socket at the row, or it has a port, or no memory. -/
  | tableFull (suits : BindSuits c req) (taken : ¬ CanBind mem rows at_) :
      BindRefusedFor c rows at_ req .TableFull
  | inUse (suits : BindSuits c req) (free : CanBind mem rows at_)
      (named : req.port ≠ 0#u16) (held : PortHeld mem rows req req.port) : BindRefusedFor c rows at_ req .InUse
  /-- No port is named, and each port from 1024 on is held. -/
  | noEphemeralPort (suits : BindSuits c req) (free : CanBind mem rows at_)
      (unnamed : req.port = 0#u16) (held : ∀ port : U16, 1024 ≤ port.val → PortHeld mem rows req port) :
      BindRefusedFor c rows at_ req .NoEphemeralPort

/-- What a bind that was taken answers: a port that is not zero, the one asked for when one was and else one from 1024
on, at the ends asked for, and no live socket held it before. -/
structure BindTaken (c : Cfg) (rows : R) (at_ : Usize) (req : BindRequest) (port : ReceivePort) : Prop where
  suits : BindSuits c req
  free : CanBind mem rows at_
  nonzero : port.port ≠ 0#u16
  named : req.port ≠ 0#u16 → port.port = req.port
  drawn : req.port = 0#u16 → 1024 ≤ port.port.val
  address : port.address = req.address
  remote : port.remote = req.remote
  apart : ¬ PortHeld mem rows req port.port

variable {mem}

/-- These are the sockets that the code lets a bind take. -/
theorem canBind_iff {rows : R} {at_ : Usize} : CanBind mem rows at_ ↔ Free mem rows at_ :=
  exists_congr fun _ => and_congr_right fun _ => unbound_iff.symm

private theorem suits_of_checked {c : Cfg} {req : BindRequest} (checked : BindChecked c req none) : BindSuits c req := by
  cases checked with
  | valid held remote =>
    refine ⟨fun ra rp at_ zero => ?_, fun a at_ => held _ (by simp [bindOf, at_]), fun a ra rp address at_ => ?_⟩
    · have := (remote (toAddress ra) rp.val (by simp [bindOf, remoteOf, at_])).1
      rw [zero] at this
      exact absurd this (by decide)
    · exact (remote (toAddress ra) rp.val (by simp [bindOf, remoteOf, at_])).2.2 _ (by simp [bindOf, address])

private theorem refused_of_checked {c : Cfg} {rows : R} {at_ : Usize} {req : BindRequest} {why : BindRefusal}
    (checked : BindChecked c req (some why)) : BindRefusedFor mem c rows at_ req why := by
  rcases req with ⟨address, port, remote⟩
  cases checked with
  | portZero zero =>
    rcases remote with _ | ⟨ra, rp⟩ <;> simp only [bindOf, remoteOf, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq] at zero
    obtain rfl : rp = 0#u16 := UScalar.eq_of_val_eq zero.2
    exact .portZero rfl
  | notLocal nonzero named foreign =>
    rcases address with _ | a <;> simp only [bindOf, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at named
    subst named
    exact .notLocal (fun ra rp at_ zero => nonzero (toAddress ra) (by simp_all [bindOf, remoteOf])) rfl foreign
  | familyMismatch named held far positive differ =>
    rcases address with _ | a <;> simp only [bindOf, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at named
    rcases remote with _ | ⟨ra, rp⟩ <;> simp only [bindOf, remoteOf, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq] at far
    obtain ⟨rfl, rfl⟩ := far
    subst named
    exact .familyMismatch rfl held rfl (fun zero => by rw [zero] at positive; exact absurd positive (by decide)) differ

/-- No two reasons hold at once. -/
private theorem BindRefusedFor.unique {c : Cfg} {rows : R} {at_ : Usize} {req : BindRequest} {why other : BindRefusal}
    (first : BindRefusedFor mem c rows at_ req why) (second : BindRefusedFor mem c rows at_ req other) :
    why = other := by
  cases first <;> cases second <;> first | rfl | (exfalso; grind [BindSuits])

/-- A bind that was taken had no reason to be refused. -/
private theorem BindTaken.not_refused {c : Cfg} {rows : R} {at_ : Usize} {req : BindRequest} {port : ReceivePort}
    {why : BindRefusal} (taken : BindTaken mem c rows at_ req port) : ¬ BindRefusedFor mem c rows at_ req why := by
  obtain ⟨suits, free, nonzero, named, drawn, address, remote, apart⟩ := taken
  intro refused
  cases refused <;> grind [BindSuits]

/-- A write of a port that is not zero into a socket that is there is taken. -/
private theorem written {s next : Udp X M P R AD} {at_ : Usize} {req : BindRequest} {outcome : BindOutcome}
    {sock : Socket M P} (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (nonzero : req.port ≠ 0#u16)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
    (write : BindRowRun mem s at_ req outcome next) :
    outcome = .Bound { address := req.address, port := req.port, remote := req.remote } := by
  cases write with
  | missing gone =>
    obtain ⟨_, _, seen⟩ := rows.law.agree s.rows at_
    cases Library.ok_inj (seen.row.symm.trans row)
    cases (Library.ok_pair_inj (seen.row_mut.symm.trans gone)).1
  | wrote _ bind _ =>
    exact (Library.ok_pair_inj (bind.symm.trans (socket_bind_bound _ _ _ _ _ req nonzero))).1

/-- What `bind_at` answers has its condition, on a table whose bound sockets are the receive ports of a host. -/
theorem bind_at_answers {c : Cfg} {n : Usize} {s next : Udp X M P R AD} {q : Run}
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s')
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c) {at_ : Usize} {req : BindRequest}
    {outcome : BindOutcome} (ran : Udp.bind_at mem s at_ req = ok (outcome, next)) :
    match outcome with
    | .Refused why => BindRefusedFor mem c s.rows at_ req why
    | .Bound port => BindTaken mem c s.rows at_ req port := by
  have reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i =>
    let ⟨o, _, seen⟩ := rows.law.agree s.rows i; ⟨o, seen.row⟩
  have inside : ∀ {ask : BindRequest} {j : Usize},
      Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows ask j → j.val < n.val := by
    rintro ask j ⟨_, read, _⟩
    by_contra past
    cases Library.ok_inj (read.symm.trans (rows.past s.rows n j count (Nat.le_of_not_lt past)))
  obtain ⟨told, invalid, checked⟩ :=
    bind_invalid_spec mem cfg config.source4 config.source6 config.addresses req
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | invalid refused =>
    cases Library.ok_inj (invalid.symm.trans refused)
    exact refused_of_checked checked
  | missing valid row =>
    cases Library.ok_inj (invalid.symm.trans valid)
    refine .tableFull (suits_of_checked checked) ?_
    rintro ⟨_, there, _⟩
    cases Library.ok_inj (row.symm.trans there)
  | occupied valid row bound =>
    cases Library.ok_inj (invalid.symm.trans valid)
    refine .tableFull (suits_of_checked checked) ?_
    intro can
    obtain ⟨_, there, free⟩ := canBind_iff.mp can
    cases Library.ok_inj (row.symm.trans there)
    cases Library.ok_inj (bound.symm.trans free)
  | noPort valid row free zero draw select =>
    cases Library.ok_inj (invalid.symm.trans valid)
    exact .noEphemeralPort (suits_of_checked checked) (canBind_iff.mpr ⟨_, row, free⟩) zero
      (select_ephemeral_none mem (s := drewPort s) count ports reads select)
  | drawn valid row free zero draw select write =>
    cases Library.ok_inj (invalid.symm.trans valid)
    obtain ⟨_, again, _, chosen⟩ := select_ephemeral_spec mem (s := drewPort s) count ports reads req _
    cases Library.ok_inj (again.symm.trans select)
    obtain ⟨range, nonzero, apart⟩ := chosen _ rfl
    obtain rfl := written (s := drewPort s) (req := { req with port := _ }) rows nonzero row write
    exact { suits := suits_of_checked checked, free := canBind_iff.mpr ⟨_, row, free⟩, nonzero, named := fun named => absurd zero named
            drawn := fun _ => range, address := rfl, remote := rfl
            apart := fun ⟨j, clash⟩ => apart j (inside clash) clash }
  | inUse valid row free named overlap =>
    cases Library.ok_inj (invalid.symm.trans valid)
    obtain ⟨_, again, clash⟩ := port_overlaps_spec mem s req n count reads
    cases Library.ok_inj (again.symm.trans overlap)
    obtain ⟨j, _, clash⟩ := clash.1 rfl
    exact .inUse (suits_of_checked checked) (canBind_iff.mpr ⟨_, row, free⟩) named ⟨j, clash⟩
  | named valid row free named apart write =>
    cases Library.ok_inj (invalid.symm.trans valid)
    obtain ⟨_, again, clash⟩ := port_overlaps_spec mem s req n count reads
    cases Library.ok_inj (again.symm.trans apart)
    obtain rfl := written rows named row write
    exact { suits := suits_of_checked checked, free := canBind_iff.mpr ⟨_, row, free⟩, nonzero := named, named := fun _ => rfl
            drawn := fun zero => absurd zero named, address := rfl, remote := rfl
            apart := fun ⟨j, held⟩ => by cases clash.2 ⟨j, inside held, held⟩ }

/-- **What a bind answers.** On a host the rules follow, a bind of the socket at `at_` is refused for a reason exactly
when that reason's condition holds, and else it answers a receive port as `BindTaken` says. -/
theorem udp_bind_answers {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize} {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    {at_ : Usize} {req : BindRequest} {outcome : BindOutcome} (ran : Udp.bind_at mem s at_ req = ok (outcome, next)) :
    (∀ why, outcome = .Refused why ↔ BindRefusedFor mem c s.rows at_ req why) ∧
      ∀ port, outcome = .Bound port → BindTaken mem c s.rows at_ req port := by
  have answer := bind_at_answers related.sim.config related.sim.count related.sim.ports rows cfg ran
  cases outcome with
  | Refused _ =>
    refine ⟨fun why => ⟨fun told => ?_, fun holds => ?_⟩, fun _ told => by cases told⟩
    · cases told; exact answer
    · rw [BindRefusedFor.unique answer holds]
  | Bound port =>
    refine ⟨fun why => ⟨fun told => (by cases told), fun holds => absurd holds answer.not_refused⟩, fun _ told => ?_⟩
    cases told; exact answer

#print axioms bind_at_answers
#print axioms udp_bind_answers

end UdpLayerTop
