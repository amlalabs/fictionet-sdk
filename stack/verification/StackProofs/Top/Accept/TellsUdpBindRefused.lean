import StackProofs.Top.Accept.TellsUdpCalls
import StackProofs.Top.Accept.UdpSocketThere
import UdpLayer.Top.BindAnswers

/-! # `Tells`: a refused `bind` of a UDP socket

The reason that `bind` answers holds: the program does not have the socket, it is bound already, another socket holds
the port for the address, or no port is named and each ephemeral port is held.

NOT PROVED: that the interface does not hold the address when the answer is `NotLocal`. It is false of the code (#1530,
#643): UDP compares with its own copy of the addresses, which is older until a poll or `sync_sockets` renews it, and
which has at most four of a family. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint} {e : sockets.udp.BindError}
  {now : p.UdpTable}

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

theorem bindRefused_of_run (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (.Err e, now))
    (here : e ≠ .NotLocal) (r' : Records) (addressing : iface.Addressing) :
    BindRefused s r' g addressing handle endpoint e := by
  generalize answered : core.result.Result.Err e = answer at ran
  cases udpSockets_checked_bind_of_run ran with
  | invalidHandle _ lookup => cases answered; exact .handle (stands.program.udp_unheld lookup)
  | missingRow _ lookup row => exact (udp_row_there stands.reached stands.holds lookup row).elim
  | occupiedRow _ _ lookup read occupied =>
    cases answered
    have known := stands.names.selected stands.program minted lookup
    simp only [udpNames, udpNameAt, read, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at known
    refine .bound ?_
    cases bound : g.port handle with
    | none => rw [bound] at known; exact (occupied known.2).elim
    | some _ => rfl
  | checked _ row outcome _ _ read free run =>
    obtain ⟨_, _, ⟨_, _, body, _, _, _⟩, _⟩ := stands.reached.udp.aligned
    have why := bind_at_answers body.config body.count body.ports (udpRowsOkOfLawful p.storage.udpLayer.rows)
      body.config.cfg_ok run
    cases outcome with
    | Bound _ => cases answered
    | Refused _ =>
      cases why with
      | portZero remote | familyMismatch _ _ remote => cases remote
      | notLocal => cases answered; exact (here rfl).elim
      | tableFull _ taken => exact (taken ⟨row, read, free⟩).elim
      | inUse _ _ _ held =>
        cases answered
        obtain ⟨other, slot, at_, covers⟩ := holder_of_held stands.names held
        exact .inUse other slot at_ covers
      | noEphemeralPort _ _ unnamed held =>
        cases answered
        refine .noPort unnamed fun port range => ?_
        obtain ⟨other, slot, at_, -⟩ := holder_of_held stands.names (held port (Nat.le_trans (by decide) range))
        exact ⟨other, slot, at_⟩

/-- `TellsCall` for each reason but `NotLocal`. -/
theorem tellsCall_bindUdp_refused (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (.Err e, now))
    (here : e ≠ .NotLocal) :
    TellsCall o s (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint (.Err e) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items} addressing stands saw _ _ read => ?_
  have calls : udpCalls (ordinaryIn items) = [] := by
    rcases saw.udp_record rfl rfl with ⟨_, ⟨rfl, -⟩, rfl⟩ | ⟨_, _, outcome, _, ⟨found, there, free⟩, run, _, _, _, -, rfl⟩
    · rw [no_items read rfl]; rfl
    · have told := congrArg (·.1) (Library.ok_inj
        ((udpSockets_checked_bind_of_layer_run found there free run).symm.trans ran))
      cases outcome with
      | Bound _ => cases told
      | Refused _ => rw [items_of_ran read]; rfl
  exact ⟨g, rfl, calls, rfl, bindRefused_of_run stands minted ran here _ addressing⟩

#print axioms bindRefused_of_run
#print axioms tellsCall_bindUdp_refused

end StackAccept
