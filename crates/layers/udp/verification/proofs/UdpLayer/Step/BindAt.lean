import UdpLayer.Step.BindStep

/-! # A bind on a named row keeps `Sim`

`bind_at_sim_from_rows`: `Udp::bind_at` on any unbound socket is `rfc/udp`'s
bind rule, and keeps `Sim`; for port zero the ephemeral port it draws is the
one `rfc/udp`'s draw gives. Nothing asks that the row be the first free one. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop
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

/-- `bind_at` on any unbound row is `rfc/udp`'s bind rule (`Step` on `.bind`):
refused for remote port zero (RFC 8085 5.1), for an address the host does not
hold (RFC 1122 4.1.5), for two address families, when an ephemeral bind finds
no port (`NoEphemeralPort`), and when an explicit port overlaps a receive port
of the host (`InUse`); otherwise the receive port is created on that row, and
`Sim` is kept. -/
theorem bind_at_sim_from_rows
    {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (hcfg : CfgOk c)
    {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken} (rowView : RowsWithSends mem c s q ups n g) {F : Usize}
    (free : Free mem s.rows F)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ outcome s', Returns (Udp.bind_at mem s F req) (outcome, s')
      (BindStep mem facts c s q ups n g req out (some (.Bound outcome (boundHandle F outcome))) s') := by
  obtain ⟨sock, row, unbound⟩ := id free
  obtain ⟨o, invalid, checked⟩ :=
    bind_invalid_spec mem hcfg hs.config.source4 hs.config.source6 hs.config.addresses req
  cases checked with
  | portZero remote =>
    exact ⟨_, s, (bind_at_effect mem _ _ _ _ _).mpr (.invalid invalid),
      .refused rules rfl (.inr ⟨_, remote⟩) rfl rfl hs⟩
  | notLocal _ address foreign =>
    exact ⟨_, s, (bind_at_effect mem _ _ _ _ _).mpr (.invalid invalid),
      .refused rules rfl ⟨_, address, foreign⟩ rfl rfl hs⟩
  | familyMismatch address _ remote _ differ =>
    exact ⟨_, s, (bind_at_effect mem _ _ _ _ _).mpr (.invalid invalid),
      .refused rules rfl (UdpClause.familyMismatch_iff.mpr ⟨_, _, _, { address, remote, differ }⟩) rfl rfl hs⟩
  | valid held remote =>
    by_cases zero : req.port = 0#u16
    · obtain ⟨rand, port, draw, select, selects, chosen⟩ := select_drawn hRows hs zero
      cases port with
      | none =>
        exact ⟨_, _, (bind_at_effect mem _ _ _ _ _).mpr (.noPort invalid row unbound zero draw select),
          .no_port rules hs zero selects⟩
      | some port =>
        obtain ⟨named, apart⟩ := chosen port rfl
        obtain ⟨s', write⟩ := bind_drawn_step rules hM hRows hs rowView free zero named apart selects held remote
        exact ⟨_, s', (bind_at_effect mem _ _ _ _ _).mpr
          (.drawn invalid row unbound zero draw select ((bind_row_effect mem _ _ _ _ _).mp write.returns)), write.after⟩
    · obtain ⟨b, overlap, clash⟩ := port_overlaps_spec mem s req n hs.count fun i =>
        let ⟨o, _, access⟩ := hRows.law.agree s.rows i; ⟨o, access.row⟩
      cases b
      · obtain ⟨s', write⟩ := bind_named_step rules hM hRows hs rowView free zero
          (fun j inside hit => by cases clash.2 ⟨j, inside, hit⟩) held remote
        exact ⟨_, s', (bind_at_effect mem _ _ _ _ _).mpr
          (.named invalid row unbound zero overlap ((bind_row_effect mem _ _ _ _ _).mp write.returns)), write.after⟩
      · obtain ⟨j, inside, socket, read, bound, hits⟩ := clash.1 rfl
        exact ⟨_, s, (bind_at_effect mem _ _ _ _ _).mpr (.inUse invalid row unbound zero overlap),
          .refused rules rfl ⟨portOfSock socket, (hs.ports _).2 ⟨j, socket, ⟨inside, read, bound⟩, rfl⟩, hits⟩ rfl rfl hs⟩

end UdpLayerSim
