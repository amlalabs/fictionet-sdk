import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Accept.UdpSendSizes
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Accept.UdpSourceChosen
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEnds
import StackProofs.Top.Glue.UdpEndsNow
import StackProofs.Top.Glue.UdpStackHolds

/-! # Why a datagram may not go now

Each refusal of `ends_now`, which the three SENDs of a UDP socket ask, has a reason of `DatagramRefused`
(`datagramRefused_of_ends_now`). Want of room is the queue's own, and is not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r r' : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {why : sockets.udp.UdpSendError}

theorem unspecified_iff {a : addresses.Address} : Unspecified a ↔ (toAddress a).zero = true := by
  cases a <;> simp [Unspecified, valueOf, UdpLayerTop.toAddress_v4_zero, UdpLayerTop.toAddress_v6_zero, UScalar.eq_equiv]

theorem sameFamily_iff {a b : addresses.Address} : udpSameFamily a b ↔ isV6 a = isV6 b := by
  cases a <;> cases b <;> simp [udpSameFamily, isV6]

/-- The entry a handle selects is the one it names. -/
theorem udpNamed_of_selected (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry) : UdpNamed before.sockets handle entry :=
  let ⟨_, entries, here⟩ := selected.read
  ⟨minted, ⟨_, entries, by rw [← selected.row]; exact here⟩, selected.tag⟩

/-- What the program knows of the socket is what its row has. -/
theorem udp_row_names (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row)) :
    row.address = g.bound handle ∧ row.port = (g.port handle).elim 0#u16 Prod.snd := by
  have known := stands.names.selected stands.program minted selected
  simpa only [udpNames, udpNameAt, read, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] using known

/-- A bound row is the slot and the port the program knows. -/
theorem udp_row_port (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row)) (bound : row.port ≠ 0#u16) :
    g.port handle = some (slot, row.port) := by
  have port := (udp_row_names stands minted selected.selected read).2
  have socket := stands.program.udp handle entry (udpNamed_of_selected minted selected)
  cases known : g.port handle with
  | none => rw [known] at port; exact (bound port).elim
  | some at_ =>
    rw [known] at port
    exact congrArg some (Prod.ext (UScalar.eq_of_val_eq ((socket.slot _ _ known).trans selected.row.symm)) port.symm)

/-- Only a send from 0.0.0.0 under the permission has no check. -/
theorem unspecified_check {c : UdpLayerSim.Cfg} {source remote : addresses.Address} {check : SourceCheck}
    (ends : UdpSendEnds c row to_ source remote check) (zero : check = .Unspecified) :
    row.bootstrap = .Acquiring ∧ Unspecified source := by
  rcases ends.check with ⟨-, boot, -, rfl⟩ | plain
  · exact ⟨boot, unspecified_iff.mpr (by decide)⟩
  · subst zero; rcases plain with is_ | ⟨is_, -⟩ <;> cases is_

/-- The source found may not go. -/
private theorem refused_of_source (stands : StandsWith o s n before m g r) (valid : AddressesHeld before.ifaceState.cx)
    (log : r'.ipLog = m.ipLog) (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (address : row.address = g.bound handle) {mode : fictionet_interface_datagrams.DfMode}
    {ends : addresses.Address × addresses.Address × SourceCheck}
    (found : udpSendEnds p.udp before.ifaceState.stack mode row to_ len = ok (.Ok ends))
    (refused : udpSourceRefused before.ifaceState.stack row.bootstrap ends = ok true) :
    DatagramRefused s r' g before.ifaceState.cx.addressing handle len.val to_ .Unaddressable := by
  obtain ⟨source, remote, check⟩ := ends
  have found := udpSendEnds_taken found
  obtain ⟨_, _, _, state⟩ := stands.reached.udp.carrier.rows
  have away : (toAddress source).zero = true ∨ ¬ IpHas before.ifaceState.stack.ip source := by
    by_cases check_ : check = .Unspecified
    · exact .inl (unspecified_iff.mp (unspecified_check (udpSendEnds_of_run (state.checks slot row read) found) check_).2)
    rcases source_unheld_of_unheld ((udpSourceRefused_named check_).symm.trans refused) with
      ⟨-, no⟩ | ⟨zero, -⟩ | ⟨zero, -⟩
    · exact .inr (holdsSource_reads no)
    all_goals exact .inl zero
  have named (at_ : to_.local = some source ∨ g.bound handle = some source) :
      DatagramRefused s r' g before.ifaceState.cx.addressing handle len.val to_ .Unaddressable := by
    refine .source source at_ (.inr (away.imp unspecified_iff.mpr fun missing => ?_))
    rw [ipHas_iff stands.reached stands.holds.ip log, not_and_not_right] at missing
    exact (Classical.em _).elim (fun held => .inr (missing held)) .inl
  obtain ⟨-, -, -, -, -, given, sourced, from_⟩ := udpSplitEnds_source found
  cases sourced with
  | named some_ =>
    cases from_ with
    | inCall asked => exact named (.inl asked)
    | bound _ at_ => exact named (.inr (address.symm.trans at_))
    | wildcard asked at_ => exact (some_.elim (· asked) (· at_)).elim
  | nothing unnamed free picked => exact .noSource (noSource_of_none stands.reached valid stands.holds.ip log picked)
  | chosen _ _ picked =>
    cases from_ with
    | bound asked | wildcard asked => cases asked
    | inCall asked =>
      obtain rfl := Option.some.inj asked
      exact (away.elim (fun zero => nomatch zero.symm.trans picked.nonzero)
        (· (ipHas_of_picked stands.reached picked))).elim

theorem datagramRefused_of_ends_now (stands : StandsWith o s n before m g r)
    (valid : AddressesHeld before.ifaceState.cx) (minted : handle.tag ≠ 0#u64) (log : r'.ipLog = m.ipLog)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (now : UdpEndsNow p.udp before.sockets.udp before.ifaceState.stack slot entry.df_mode to_ len (.Err why)) :
    DatagramRefused s r' g before.ifaceState.cx.addressing handle len.val to_ why := by
  cases now with
  | noRow _ missing => exact (udp_row_there stands.reached stands.holds selected.selected missing).elim
  | source read found refused =>
    exact refused_of_source stands valid log read (udp_row_names stands minted selected.selected read).1 found refused
  | ends read refused =>
    obtain ⟨address, port⟩ := udp_row_names stands minted selected.selected read
    obtain ⟨limits, found, refused⟩ := Library.bind_ok_inv refused
    obtain ⟨asked, sourced, refused⟩ := udpEndsFrom_inv refused
    have remote := sourced.remote
    cases ends_of_refused refused with
    | unbound none_ =>
      refine .unbound ?_
      cases bound : g.port handle with
      | none => rfl
      | some at_ =>
        rw [bound] at port
        exact (stands.names.nonzero _ _ _ bound (port.symm.trans none_)).elim
    | remote none_ =>
      rw [remote] at none_
      refine .remote (none_.imp_left fun no => ?_)
      cases there : to_.remote.address <;> simpa [there, remoteGiven, Unspecified, valueOf, UScalar.eq_equiv] using no
    | disabled off =>
      rw [remote] at off
      obtain ⟨six, small⟩ := narrow_of_disabled stands.reached stands.holds found off
      exact .narrow six small
    | large enabled over =>
      rw [remote] at enabled over
      rcases large_of_limits stands.reached stands.holds log found enabled over with more | ⟨asks, less⟩
      · exact .large more
      · have options := (stands.program.udp handle entry (udpNamed_of_selected minted selected)).options
        exact .whole (by rw [options]; exact asks) to_.remote.address (less _)
    | @source a named other =>
      rw [remote, sameFamily_iff] at other
      refine .source a ?_ (.inl other)
      cases sourced with
      | named => exact named.imp_right fun ⟨_, at_⟩ => address.symm.trans at_
      | nothing _ free => exact named.elim .inl fun ⟨_, at_⟩ => nomatch free.symm.trans at_
      | chosen _ _ picked =>
        obtain is_ | ⟨no, _⟩ := named
        · obtain rfl := Option.some.inj is_
          exact (other (family_of_picked picked)).elim
        · cases no

/-- It is never for want of room. -/
theorem ends_now_room {mode : fictionet_interface_datagrams.DfMode}
    (now : UdpEndsNow p.udp before.sockets.udp before.ifaceState.stack slot mode to_ len (.Err why)) :
    why ≠ .WouldBlock := by
  cases now with
  | noRow | source => exact nofun
  | ends _ refused =>
    obtain ⟨_, -, refused⟩ := Library.bind_ok_inv refused
    obtain ⟨_, -, refused⟩ := udpEndsFrom_inv refused
    cases ends_of_refused refused <;> exact nofun

#print axioms datagramRefused_of_ends_now
#print axioms ends_now_room

end StackAccept
