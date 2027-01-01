import IpLayer.Top.HeaderHop4
import IpLayer.Top.HeaderHop6
import IpLayer.Top.HeaderMost
import IpLayer.Top.Pads
import IpLayer.Top.RoutesClock

/-! # The header for a request that IP can carry -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- If the same request can go by the same next hop, IP supplies the same header to Link. -/
theorem ready_header_eq {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {old new : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (first : Host.header_for mem before.host request = ok (.Now old))
    (again : Host.header_for mem after.host request = ok (.Now new))
    (hop : old.requested.next_hop = new.requested.next_hop) : old = new := by
  have len : old.len.val = new.len.val := by
    cases destination : request.destination with
    | V4 _ => exact (header_len4 ⟨_, destination⟩ first).trans (header_len4 ⟨_, destination⟩ again).symm
    | V6 _ => exact (header_len6 destination first).trans (header_len6 destination again).symm
  obtain ⟨_, oldLeast, oldBytes, oldTos⟩ := IpLayerPads.header_frame_shape mem before request old first
  obtain ⟨_, newLeast, newBytes, newTos⟩ := IpLayerPads.header_frame_shape mem after request new again
  have bytes := UScalar.eq_of_val_eq (oldBytes.trans ((congrArg (· + request.payload.val) len).trans newBytes.symm))
  have least := UScalar.eq_of_val_eq (oldLeast.trans newLeast.symm)
  have len := UScalar.eq_of_val_eq len
  have tos := oldTos.trans newTos.symm
  cases old with
  | mk _ requestOld _ =>
    cases new with
    | mk _ requestNew _ =>
      cases requestOld
      cases requestNew
      cases len
      cases least
      cases hop
      cases bytes
      cases tos
      rfl

section Routed

variable {c c' : Config} {e4 e4' : List Cidr4} {e6 e6' : Addresses6}
  {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6} {g4 g4' : List U32} {g6 g6' : List U128}
  {q q' : Whole.State} {v w : IpHostView} {t : U64}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- A short IPv4 request from a held address gets the same header when its routing reading is kept. -/
theorem RoutedInv.reoffer_held4
    (oldInv : RoutedInv mem c e4 e6 r4 r6 g4 g6 before q)
    (newInv : RoutedInv mem c' e4' e6' r4' r6' g4' g6' after q')
    (old : IpReads mem before v) (new : IpReads mem after w)
    (oldAt : RoutesAt mem before t) (newAt : RoutesAt mem after t) (routed : v.Routed w)
    (aged : q'.aged = after.host.now.val) (floor : KeepsFloor4 c'.mtu.val q'.pmtu4)
    (fits : rq.payload.val + 20 ≤ min c'.mtu.val 552)
    {s d : Std.Array U8 4#usize} (source : rq.source = .V4 s) (dest : rq.destination = .V4 d)
    (held : v.holds4 (core.num.U32.from_be_bytes s) = true)
    {head answer} (first : Host.header_for mem before.host rq = ok (.Now head))
    (again : Host.header_for mem after.host rq = ok answer) :
    answer = .Now head := by
  have lives := header_lives dest first nofun
  have away := header_away dest first nofun
  have still : w.holds4 (core.num.U32.from_be_bytes s) = true := by
    rw [show w.toIpAdmissionView = _ from routed]
    exact held
  have oldHop := oldInv.header_hop4 old source dest first held lives away
  have newHop := newInv.header_hop4 new source dest again still lives away
  rw [newAt.next_hop4 new, routed.next_hop4 held, ← oldAt.next_hop4 old] at newHop
  obtain ⟨_, isHop, to_⟩ := oldHop
  cases answer with
  | Later => exact newHop.elim
  | Now next =>
    obtain ⟨_, hop, toNext⟩ := newHop
    cases isHop.symm.trans hop
    exact congrArg _ (ready_header_eq first again (to_.trans toNext.symm)).symm
  | Never why =>
    rcases newHop with ⟨-, gone⟩ | ⟨⟨most, rfl⟩, -⟩
    · rw [gone] at isHop
      cases isHop
    · have small := newInv.header_most aged floor again
      unfold OverMost at small
      rw [dest] at small
      omega

/-- An address is taken in by the routes that hold at `t`. -/
theorem taken4_at (at_ : RoutesAt mem before t) (read : IpReads mem before v) (src : U32) :
    v.takes4 src =
      (v.config.any_ip && unicastSource4 src && (selectRoute4 v.tried4 src t).any v.holds4) := by
  unfold IpAdmissionView.takes4
  rw [at_.select_route4 read]

/-- A short IPv4 request from an address taken by any-IP gets the same header when its routing reading is kept. -/
theorem RoutedInv.reoffer_taken4
    (oldInv : RoutedInv mem c e4 e6 r4 r6 g4 g6 before q)
    (newInv : RoutedInv mem c' e4' e6' r4' r6' g4' g6' after q')
    (old : IpReads mem before v) (new : IpReads mem after w)
    (oldAt : RoutesAt mem before t) (newAt : RoutesAt mem after t) (routed : v.Routed w)
    (aged : q'.aged = after.host.now.val) (floor : KeepsFloor4 c'.mtu.val q'.pmtu4)
    (fits : rq.payload.val + 20 ≤ min c'.mtu.val 552)
    {s d : Std.Array U8 4#usize} (source : rq.source = .V4 s) (dest : rq.destination = .V4 d)
    (named : core.num.U32.from_be_bytes s ≠ 0#u32)
    (unheld : v.holds4 (core.num.U32.from_be_bytes s) = false)
    {head answer} (first : Host.header_for mem before.host rq = ok (.Now head))
    (again : Host.header_for mem after.host rq = ok answer) :
    answer = .Now head := by
  let src := core.num.U32.from_be_bytes s
  let dst := core.num.U32.from_be_bytes d
  have sameView : w.toIpAdmissionView = _ := routed
  have takes : w.takes4 src = v.takes4 src := by
    rw [taken4_at newAt new, taken4_at oldAt old, sameView]
    rfl
  have still : w.holds4 src = false := by rw [sameView]; exact unheld
  have sameHop : w.nextHop4 t src dst rq.tos = v.nextHop4 t src dst rq.tos := by
    unfold IpAdmissionView.nextHop4
    rw [takes, sameView]
    rfl
  have ⟨accepts, hop, chosen, to_⟩ := oldInv.header_taken_hop4 old source dest named unheld first nofun
  have admission := newInv.admission_reads new
  have oldAdmission := oldInv.admission_reads old
  have banned : ∀ most, answer ≠ .Never (.TooLarge most) := by
    rintro most rfl
    have small := newInv.header_most aged floor again
    unfold OverMost at small
    rw [dest] at small
    omega
  have ipv4 : ∃ head, answer = .Now head := by
    cases (IpEffect.header_for_effect mem _ _ _).mp first with
    | v6 there | v6Refused there => cases dest.symm.trans there
    | unspecified _ here _ _ _ init _ =>
      cases source.symm.trans here
      have boot := Library.ok_inj ((IpEffect.initialization4_eq _ _ _).symm.trans init)
      simp only [IpEffect.initializing4, Bool.and_eq_true, decide_eq_true_eq] at boot
      exact (named boot.1.2).elim
    | held _ here _ _ _ own _ =>
      cases source.symm.trans here
      rw [oldAdmission.holds4_run, unheld] at own
      cases Library.ok_inj own
    | anyIp there here ttl top nonzero _ _ header =>
      cases source.symm.trans here
      cases dest.symm.trans there
      cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
      | routed dstTop notZero notLoop _ _ _ notBroadcast =>
        have oldTtl : IpEffect.ttl4 after.host rq = IpEffect.ttl4 before.host rq := by
          unfold IpEffect.ttl4
          rw [← new.config, ← old.config, show w.config.hop_limit = v.config.hop_limit from congrArg (·.config.hop_limit) sameView]
        have notCast : bcast4 w.addresses4 src = false := by
          rw [sameView]
          exact Library.ok_inj ((oldAdmission.broadcast4_run _).symm.trans notBroadcast)
        cases (IpEffect.header_for_effect mem _ _ _).mp again with
        | mixed where_ here => cases source.symm.trans here
        | v6 where_ | v6Refused where_ => cases dest.symm.trans where_
        | zeroTtl _ _ zero => exact (ttl (oldTtl ▸ zero)).elim
        | unspecifiedRefused _ here _ bit zero | unspecified _ here _ bit zero =>
          cases source.symm.trans here
          exact (nonzero ((Library.ok_inj (top.symm.trans bit)).trans zero)).elim
        | held _ here _ _ _ own _ =>
          cases source.symm.trans here
          rw [admission.holds4_run, still] at own
          cases Library.ok_inj own
        | unowned _ here _ _ _ _ refused =>
          cases source.symm.trans here
          rw [admission.takes4_run, takes, accepts] at refused
          cases Library.ok_inj refused
        | anyIp where_ here _ _ _ _ _ afterHeader =>
          cases source.symm.trans here
          cases dest.symm.trans where_
          cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp afterHeader with
          | refused top refused =>
            cases Library.ok_inj (dstTop.symm.trans top)
            exact (refused.elim notZero notLoop).elim
          | broadcast _ _ _ cast =>
            rw [admission.broadcast4_run, notCast] at cast
            cases Library.ok_inj cast
          | routed _ _ _ route addr made _ =>
            rw [admission.next_hop4_run, newAt.next_hop4 new, sameHop, ← oldAt.next_hop4 old, chosen] at route
            cases Library.ok_inj route
            cases addr with
            | some addr =>
              obtain ⟨_, _, header⟩ := IpEffect.header4_run mem made
              cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
              | tooLarge => exact (banned _ rfl).elim
              | now => exact ⟨_, rfl⟩
  obtain ⟨next, rfl⟩ := ipv4
  obtain ⟨_, hop', chosen', toNext⟩ := newInv.header_taken_hop4 new source dest named still again nofun
  rw [newAt.next_hop4 new, sameHop, ← oldAt.next_hop4 old, chosen] at chosen'
  cases Option.some.inj chosen'
  exact congrArg _ (ready_header_eq first again (to_.trans toNext.symm)).symm

end Routed

#print axioms ready_header_eq
#print axioms RoutedInv.reoffer_held4
#print axioms RoutedInv.reoffer_taken4

end IpLayerTop
