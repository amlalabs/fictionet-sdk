import StackProofs.Top.Accept.TellsUdpCalls
import StackProofs.Top.Accept.UdpAddressListed
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Accept.UdpUnbound
import StackProofs.Top.Glue.PollPublicPollJoinSocketsCopy
import UdpLayer.Top.BindAnswers

/-! # `Tells`: a refused `bind` of a UDP socket

The reason that `bind` answers holds: the program does not have the socket, it is bound already, another socket holds
the port for the address, no port is named and each ephemeral port is held, or the interface does not hold the address:
a bind compares with the addresses IP has when it is called. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint} {e : sockets.udp.BindError}
  {read : p.Iface} {copied now : p.UdpTable}

/-- A port that a row holds against a bind is held by a socket of the program. -/
private theorem holder_of_held (names : UdpNamesHeld before g) {address : Option addresses.Address} {asked port : U16}
    (held : PortHeld (udpMemOf p.udp) before.sockets.udp.udp.rows ⟨address, asked, none⟩ port) :
    ∃ other slot, g.port other = some (slot, port) ∧
      (address = none ∨ g.bound other = none ∨ g.bound other = address) := by
  obtain ⟨slot, row, read, bound, same, covers, -⟩ := held
  by_cases there : ∃ h ∈ g.udps, slot.val = h.row.val
  · obtain ⟨other, mine, place⟩ := there
    have known := names.held other mine slot place
    simp only [udpNames, udpNameAt, read, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at known
    obtain ⟨on, known⟩ := known
    cases at_ : g.port other with
    | none => rw [at_] at known; exact (bound known).elim
    | some place =>
      rw [at_] at known
      obtain rfl : place.2 = port := known.symm.trans (UScalar.eq_of_val_eq same)
      refine ⟨other, place.1, at_, ?_⟩
      rw [← on]
      rcases covers with every | every | equal
      · exact .inr (.inl (Option.map_eq_none_iff.mp every))
      · exact .inl (Option.map_eq_none_iff.mp every)
      · exact .inr (.inr (Option.map_injective (fun _ _ => toAddress_inj) equal))
  · have free := names.free slot fun h mine place => there ⟨h, mine, place⟩
    simp only [udpNames, udpNameAt, read, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at free
    exact (bound free.2).elim

theorem bindRefused_of_run (stands : StandsWith o s n before m g r) (valid : AddressesHeld before.ifaceState.cx)
    (minted : handle.tag ≠ 0#u64) (table : UdpBindTable before read copied)
    (ran : sockets.udp_calls.UdpSockets.bind p.udp copied handle endpoint = ok (.Err e, now)) {r' : Records}
    (log : r'.ipLog = m.ipLog) : BindRefused s r' g before.ifaceState.cx.addressing handle endpoint e := by
  have kept := table.aged.rows.names p.storage.udpLayer.rows
  have names : UdpNamesHeld (before.withUdp copied) g := stands.names.same kept ⟨rfl, rfl, rfl, rfl⟩
  have same := table.row_of handle
  generalize answered : core.result.Result.Err e = answer at ran
  cases udpSockets_checked_bind_of_run ran with
  | invalidHandle _ lookup => cases answered; exact .handle (stands.program.udp_unheld (same.symm.trans lookup))
  | missingRow slot lookup missing =>
    obtain ⟨old, _, was, _⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows slot
    cases old with
    | none => exact (udp_row_there stands.reached (same.symm.trans lookup) was).elim
    | some _ =>
      obtain ⟨_, there, -⟩ := table.aged.rows.some_ slot _ was
      cases Library.ok_inj (missing.symm.trans there)
  | occupiedRow slot _ lookup there occupied =>
    cases answered
    have known := (congrFun kept slot).trans (stands.names.selected stands.program minted (same.symm.trans lookup))
    simp only [udpNameAt, there, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at known
    refine .bound ?_
    cases bound : g.port handle with
    | none => rw [bound] at known; exact (occupied known.2).elim
    | some _ => rfl
  | checked _ row outcome _ lookup there free run =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, after, -⟩ := PublicPollAt.copyToUdp stands.reached table.1 table.2
    obtain ⟨_, _, ⟨_, _, body, _, _, _⟩, _⟩ := after.udp.aligned
    have why := bind_at_answers body.config body.count body.ports (udpRowsOkOfLawful p.storage.udpLayer.rows)
      body.config.cfg_ok run
    cases outcome with
    | Bound _ => cases answered
    | Refused _ =>
      cases why with
      | portZero remote | familyMismatch _ _ remote => cases remote
      | notLocal _ named foreign =>
        cases answered
        obtain ⟨⟨_, _, _, all, rfl⟩, -⟩ := id table
        refine .notLocal _ named (Classical.or_iff_not_imp_left.mpr fun held => by_contra fun sure => foreign ?_)
        have held := Classical.not_not.mp held
        exact listed_of_ipHas stands.reached valid all
          (Library.ok_inj (body.config.addresses.ipv4.symm.trans table.reads.ipv4))
          (Library.ok_inj (body.config.addresses.ipv6.symm.trans table.reads.ipv6)) held
          ((ipHas_iff stands.reached stands.holds.ip log _).mpr ⟨held, sure⟩)
      | tableFull _ taken => exact (taken (UdpLayerTop.canBind_iff.mpr
        ⟨row, there, stands.udp_unbound minted table lookup there free⟩)).elim
      | inUse _ _ _ held =>
        cases answered
        obtain ⟨other, slot, at_, covers⟩ := holder_of_held names held
        exact .inUse other slot at_ covers
      | noEphemeralPort _ _ unnamed held =>
        cases answered
        refine .noPort unnamed fun port range => ?_
        obtain ⟨other, slot, at_, -⟩ := holder_of_held names (held port (Nat.le_trans (by decide) range))
        exact ⟨other, slot, at_⟩

theorem tellsCall_bindUdp_refused (valid : AddressesHeld before.ifaceState.cx) (minted : handle.tag ≠ 0#u64)
    {now : p.Sockets}
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (.Err e, now)) :
    TellsCall o s (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint (.Err e) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} stands saw _ _ shown read => ?_
  obtain ⟨_, _, _, table, bind, rfl, passed⟩ := saw.bind_items read
  rw [Library.ok_inj (shown.addressing.symm.trans (public_context_reads _).addressing)]
  have log : (r.and (recordsSeen seen items)).ipLog = m.ipLog := by
    simp [Records.and, recordsSeen, (udpBind_made rfl saw).others.2.2, stands.records.ipLog]
  have calls : udpCalls (ordinaryIn items) = [] := by
    rcases passed with ⟨rfl, -⟩ | ⟨_, _, outcome, _, ⟨found, there, free⟩, run, rfl⟩
    · rfl
    · cases outcome with
      | Bound _ =>
        cases congrArg Prod.fst (Library.ok_inj
          ((udpSockets_checked_bind_of_layer_run found there free.port run).symm.trans bind))
      | Refused _ => rfl
  exact ⟨g, rfl, calls, rfl, bindRefused_of_run stands valid minted table bind log⟩

#print axioms bindRefused_of_run
#print axioms tellsCall_bindUdp_refused

end StackAccept
