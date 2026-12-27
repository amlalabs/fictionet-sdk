import UdpLayer.Step.BindRow
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Record.Clause.Host

/-! # A bind on a named row keeps `Sim`

`bind_at_sim_from_rows`: `Udp::bind_at` on any unbound socket is `rfc/udp`'s
bind rule, and keeps `Sim`; for port zero the ephemeral port it draws is the
one `rfc/udp`'s draw gives. Nothing asks that the row be the first free one. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `bind_invalid` answers, read in `rfc/udp`: the request names an
address of the host and a remote of its family, or why it does not. -/
inductive BindChecked (c : Cfg) (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    Option fictionet_interface_datagrams_with_ports.BindRefusal → Prop
  /-- The request can be a receive port of this host. -/
  | valid (held : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
      (remote : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
        1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
      BindChecked c req none
  /-- The remote port is zero. -/
  | portZero {ra : Udp.Host.Address} (remote : (bindOf req).remote = some (ra, 0)) :
      BindChecked c req (some .PortZero)
  /-- The address is not one of the host's, and the remote port is not zero. -/
  | notLocal {a : Udp.Host.Address} (remote : ∀ ra, (bindOf req).remote ≠ some (ra, 0))
      (address : (bindOf req).address = some a) (foreign : a ∉ hostAddressesOf c) : BindChecked c req (some .NotLocal)
  /-- The address is the host's, and it and the remote, whose port is not zero, are of two families. -/
  | familyMismatch {a ra : Udp.Host.Address} {rp : Nat} (address : (bindOf req).address = some a)
      (held : a ∈ hostAddressesOf c) (remote : (bindOf req).remote = some (ra, rp)) (positive : 1 ≤ rp) (differ : a.sameFamily ra = false) :
      BindChecked c req (some .FamilyMismatch)

theorem bind_invalid_spec {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6)
    (hA : UdpEffect.ReadsAs mem.AddressListInst s.addresses c.addrs)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ o, Udp.bind_invalid mem s req = ok o ∧ BindChecked c req o := by
  rcases req with ⟨addr, port, rem⟩
  cases rem with
  | none =>
    cases addr with
    | none =>
      exact ⟨none, rfl, .valid (fun a h => by simp [bindOf] at h)
        (fun _ _ h => by simp [bindOf, remoteOf] at h)⟩
    | some a =>
      obtain ⟨b, own, ownIff⟩ := own_spec (X := X) mem hcfg hs4 hs6 hA a
      cases b
      · exact ⟨some .NotLocal, by unfold Udp.bind_invalid; simp [own],
          .notLocal (a := toAddress a) (by simp [bindOf, remoteOf]) (by simp [bindOf]) (fun h => by cases ownIff.2 h)⟩
      · exact ⟨none, by unfold Udp.bind_invalid; simp [own],
          .valid (fun a' h => by simp [bindOf] at h; subst h; exact ownIff.1 rfl)
            (fun _ _ h => by simp [bindOf, remoteOf] at h)⟩
  | some p =>
    rcases p with ⟨ra, rp⟩
    by_cases zero : rp = 0#u16
    · subst zero
      exact ⟨some .PortZero, by unfold Udp.bind_invalid; rfl,
        .portZero (ra := toAddress ra) (by simp [bindOf, remoteOf])⟩
    have positive : 1 ≤ rp.val := by
      have : rp.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      omega
    have unfolded : Udp.bind_invalid mem s { address := addr, port := port, remote := some (ra, rp) } =
        (match addr with
        | none => ok none
        | some a => do
          let b ← Udp.own mem s a
          if b then
            let b1 ← same_family a ra
            if b1 then ok none else ok (some .FamilyMismatch)
          else ok (some .NotLocal)) := by
      rcases rp with ⟨⟨⟨n, hn⟩⟩⟩
      cases n with
      | zero => exact (zero (UScalar.eq_of_val_eq rfl)).elim
      | succ k => cases addr <;> (unfold Udp.bind_invalid; rfl)
    rw [unfolded]
    cases addr with
    | none =>
      refine ⟨none, rfl, .valid (fun a h => by simp [bindOf] at h) (fun ra' rp' h => ?_)⟩
      simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨positive, by scalar_tac, fun la hla => by simp [bindOf] at hla⟩
    | some a =>
      obtain ⟨b, own, ownIff⟩ := own_spec (X := X) mem hcfg hs4 hs6 hA a
      cases b
      · exact ⟨some .NotLocal, by simp [own],
          .notLocal (a := toAddress a) (by simp [bindOf, remoteOf]; omega) (by simp [bindOf])
            (fun h => by cases ownIff.2 h)⟩
      · have family := UdpEffect.same_family_spec a ra
        cases alike : (toAddress a).sameFamily (toAddress ra) <;> rw [alike] at family
        · exact ⟨some .FamilyMismatch, by simp [own, family],
            .familyMismatch (a := toAddress a) (ra := toAddress ra) (rp := rp.val)
              (by simp [bindOf]) (ownIff.1 rfl) (by simp [bindOf, remoteOf]) positive alike⟩
        · refine ⟨none, by simp [own, family],
            .valid (fun a' h => by simp [bindOf] at h; subst h; exact ownIff.1 rfl)
              (fun ra' rp' h => ?_)⟩
          simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨positive, by scalar_tac, fun la hla => by
            simp [bindOf] at hla; subst hla; exact alike⟩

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

/-- What a bind on the row `F` is, answered with `outcome` in state `s'`:
`rfc/udp`'s bind rule for the request, `Sim` after it, and the send queues it
leaves (`BindQueues`). The answer handed up names `F` once it is bound. -/
def BindStep (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken) (req : fictionet_interface_datagrams_with_ports.BindRequest)
    (out : Slice U8) (x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg))
    (s' : Udp X M P R AD) : Prop :=
  let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
  let e : Udp.Host.Event Msg :=
    .bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)
  ∃ r host',
    let q' : Udp.Host.Run :=
      { q with
        host := host'
        ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds e (.bind r) }
    HostAnswer mem c q.host e (.bind r) host' (x, out) s' q' ups n ∧
      BindQueues mem c s s' q' (ups ++ [.answer (x, out)]) n g

/-- `bind_at` on any unbound row is `rfc/udp`'s bind rule (`Step` on `.bind`):
refused for remote port zero (RFC 8085 5.1), for an address the host does not
hold (RFC 1122 4.1.5), for two address families, when an ephemeral bind finds
no port (`NoEphemeralPort`), and when an explicit port overlaps a receive port
of the host (`InUse`); otherwise the receive port is created on that row, and
`Sim` is kept. -/
theorem bind_at_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c)
    {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken} (rowView : RowsWithSends mem c s q ups n g) {F : Usize}
    (free : Free mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows F)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ outcome s', Returns (Udp.bind_at mem s F req) (outcome, s')
      (BindStep mem c s q ups n g req out (some (.Bound outcome (boundHandle F outcome))) s') := by
  unfold BindStep
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hd
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  have hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
  obtain ⟨sock, row, unbound⟩ := id free
  obtain ⟨o, invalid, checked⟩ :=
    bind_invalid_spec mem hcfg hs.config.source4 hs.config.source6 hs.config.addresses req
  have kept : ∀ r, Sim mem c s q (ups ++ [.answer (some (.Bound (.Refused r) none), out)]) n :=
    fun r => sim_ups hs (fun j => by rw [handlePort_append])
  cases checked with
  | portZero remote =>
    exact ⟨_, s, { returns := (bind_at_effect mem _ _ _ _ _).mpr (.invalid invalid)
                   after := ⟨.refused .portZero, q.host,
                    { step := ⟨Or.inr ⟨_, remote⟩, hh.symm⟩, answer := rfl, sim := kept _ },
                    Or.inl rfl⟩ }⟩
  | notLocal _ address foreign =>
    exact ⟨_, s, { returns := (bind_at_effect mem _ _ _ _ _).mpr (.invalid invalid)
                   after := ⟨.refused .notLocal, q.host,
                    { step := ⟨⟨_, address, foreign⟩, hh.symm⟩, answer := rfl, sim := kept _ },
                    Or.inl rfl⟩ }⟩
  | familyMismatch address _ remote _ differ =>
    exact ⟨_, s, { returns := (bind_at_effect mem _ _ _ _ _).mpr (.invalid invalid)
                   after := ⟨.refused .familyMismatch, q.host,
                    { step := ⟨UdpClause.bind_familyMismatch_iff.mpr ⟨_, _, _,
                        { address := address, remote := remote, differ := differ }⟩, hh.symm⟩,
                      answer := rfl, sim := kept _ }, Or.inl rfl⟩ }⟩
  | valid held remote =>
    by_cases zero : req.port = 0#u16
    · -- Port zero: the ephemeral port `rfc/udp`'s draw gives.
      have reqZero : (bindOf req).port = 0 := by simp [bindOf, zero]
      obtain ⟨rand, draw⟩ : ∃ r, ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok r :=
        ⟨_, ephemeral_draw_eq _ _⟩
      have drawn : d = { rand := rand.val } :=
        ephemeralDrawOf_eq c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
          s.ephemeral_binds rand hs.ephemeral.2 (by rw [← hs.ephemeral.1]; exact draw)
      have advanced := drew_port_sim mem hs
      obtain ⟨po, select, selects, chosen⟩ :=
        select_ephemeral_spec (X := X) mem advanced.count advanced.ports hR req rand
      have unchanged : ({ (bindOf req) with port := 0 } : Udp.Host.BindRequest) = bindOf req := by
        rcases req with ⟨addr, port, rem⟩
        simp only [bindOf] at *
        rw [zero]; rfl
      rw [unchanged, ← drawn] at selects
      rcases po with _ | port
      · refine ⟨_, _, { returns := (bind_at_effect mem _ _ _ _ _).mpr
                          (.noPort invalid row unbound zero draw select)
                        after := ⟨.refused .noEphemeralPort, q.host,
                          { step := ⟨⟨reqZero, selects⟩, hh.symm⟩, answer := rfl, sim := ?_ },
                          Or.inl rfl⟩ }⟩
        simpa [Udp.Host.nextEphemeralBinds, reqZero] using
          sim_ups advanced (fun j => by rw [handlePort_append])
      · obtain ⟨-, named, apart⟩ := chosen port rfl
        obtain ⟨s', write⟩ := bind_row_sim mem hM hRows advanced
          (g := g) ⟨fun i socket inside read => row_congr (rowView.1 i socket inside read) rfl rfl, rowView.2⟩
          { req with port := port } out named free apart
        obtain ⟨fresh, sim, sends⟩ := write.after
        refine ⟨_, s', { returns := (bind_at_effect mem _ _ _ _ _).mpr
                          (.drawn invalid row unbound zero draw select
                            ((bind_row_effect mem _ _ _ _ _).mp write.returns))
                         after := ⟨.bound (bindOf { req with port := port }).receivePort, _,
                          { step := ⟨UdpClause.bound_iff.mpr
                              { address_held := held, remote_ok := remote, fresh := fresh,
                                port := Or.inr { zero := reqZero, selected := ⟨port.val, rfl, selects⟩ } },
                              rfl⟩,
                            answer := rfl, sim := ?_ }, ?_⟩ }⟩
        · simpa [Udp.Host.nextEphemeralBinds, reqZero, boundHandle] using sim
        · simpa [Udp.Host.nextEphemeralBinds, reqZero, boundHandle, BindQueues, drewPort] using sends
    · have reqNamed : (bindOf req).port ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      obtain ⟨b, overlap, clash⟩ := port_overlaps_spec mem s req n hs.count hR
      cases b
      · obtain ⟨s', write⟩ := bind_row_sim mem hM hRows hs rowView req out zero free
          (fun j inside hit => by cases clash.2 ⟨j, inside, hit⟩)
        obtain ⟨fresh, sim, sends⟩ := write.after
        refine ⟨_, s', { returns := (bind_at_effect mem _ _ _ _ _).mpr
                          (.named invalid row unbound zero overlap
                            ((bind_row_effect mem _ _ _ _ _).mp write.returns))
                         after := ⟨.bound (bindOf req).receivePort, _,
                          { step := ⟨UdpClause.bound_iff.mpr
                              { address_held := held, remote_ok := remote, fresh := fresh,
                                port := Or.inl ⟨rfl, (by
                                  simp [bindOf, Udp.Host.BindRequest.receivePort]; scalar_tac)⟩ },
                              rfl⟩,
                            answer := rfl, sim := ?_ }, ?_⟩ }⟩
        · simpa [Udp.Host.nextEphemeralBinds, reqNamed, boundHandle] using sim
        · simpa [Udp.Host.nextEphemeralBinds, reqNamed, boundHandle] using sends
      · obtain ⟨j, inside, socket, read, bound, hits⟩ := clash.1 rfl
        refine ⟨_, s, { returns := (bind_at_effect mem _ _ _ _ _).mpr
                          (.inUse invalid row unbound zero overlap)
                        after := ⟨.refused .inUse, q.host,
                          { step := ⟨⟨portOfSock socket, (hs.ports _).2 ⟨j, socket,
                              { lt := inside, row := read, bound := bound }, rfl⟩, hits⟩, hh.symm⟩,
                            answer := rfl, sim := ?_ }, Or.inl rfl⟩ }⟩
        simpa [Udp.Host.nextEphemeralBinds, reqNamed, boundHandle] using kept _

end UdpLayerSim
