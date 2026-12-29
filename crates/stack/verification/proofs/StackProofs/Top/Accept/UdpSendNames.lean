import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Accept.UdpSourceChosen
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEnds
import StackProofs.Top.Glue.UdpStackHolds

/-! # The ends of a datagram, as the program named them

The slot, the port and the address of the socket, and the source of a send: the one it asks for, or one the host may
choose where it was left to it (`asks_of_ends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r r' : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {loc : addresses.Address} {check : SourceCheck}

theorem unspecified_iff {a : addresses.Address} : Unspecified a ↔ (toAddress a).zero = true := by
  cases a <;> simp [Unspecified, valueOf, UdpLayerTop.toAddress_v4_zero, UdpLayerTop.toAddress_v6_zero, UScalar.eq_equiv]

theorem sameFamily_iff {a b : addresses.Address} : udpSameFamily a b ↔ isV6 a = isV6 b := by
  cases a <;> cases b <;> simp [udpSameFamily, isV6]

/-- The program's rule for the remote is the code's. -/
theorem remoteGiven_iff {a : addresses.Address} : remoteGiven a ↔ ¬ NoDestination a := by
  cases a <;> simp only [remoteGiven, NoDestination, not_iff_not] <;> scalar_tac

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
theorem unspecified_check {c : UdpLayerSim.Cfg} {source : addresses.Address} {check : SourceCheck}
    (ends : UdpSendEnds c row to_ source check) (zero : check = .Unspecified) :
    row.bootstrap = .Acquiring ∧ Unspecified source := by
  rcases ends.check with ⟨-, boot, -, rfl⟩ | plain
  · exact ⟨boot, unspecified_iff.mpr (by decide)⟩
  · subst zero; rcases plain with is_ | ⟨is_, -⟩ <;> cases is_

/-- The row takes 0.0.0.0 while the program has the permission for the socket. -/
theorem udp_row_permitted (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row)) :
    g.permitted handle = true ↔ row.bootstrap = .Acquiring := by
  have mine := (stands.program.udps handle).mpr ⟨_, udpNamed_of_selected minted selected⟩
  refine ⟨fun has => ?_, fun boot => stands.permits handle mine slot selected.row row.port ⟨row, read, rfl, boot⟩⟩
  obtain ⟨_, _, again, -, boot⟩ := stands.permitted handle mine has slot selected.row
  cases Library.ok_inj (read.symm.trans again)
  exact boot

/-- The source the text asks for is the one the call or the socket names, unless the send leaves it to the host. -/
private theorem asksSource_eq (family : ∀ a, to_.local = some a → isV6 a = isV6 to_.remote.address)
    (address : row.address = g.bound handle) (permitted : g.permitted handle = true ↔ row.bootstrap = .Acquiring) :
    g.asksSource handle to_ =
      if udpSourceLeft row.address row.bootstrap to_ then none else (udpNamed to_).or row.address := by
  obtain ⟨⟨remote, port⟩, source⟩ := to_
  unfold Program.asksSource udpSourceLeft
  rw [← address]
  rcases source with _ | a
  · cases row.address <;> simp [udpNamed]
  · have same := family a rfl
    cases a <;> cases remote <;> cases same
    · cases boot : row.bootstrap <;> simp_all [udpNamed, valueOf, isV6, UScalar.eq_equiv]
    · rename_i a _
      by_cases zero : core.num.U128.from_be_bytes a = 0#u128 <;> rw [UScalar.eq_equiv] at zero <;>
        cases row.address <;> simp_all [udpNamed, valueOf, isV6, UScalar.eq_equiv]

/-- A send that is not refused names an address of the remote's family, or none. -/
theorem asked_family {mode : fictionet_interface_datagrams.DfMode}
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack mode row to_ len = ok (.Ok (loc, check))) :
    ∀ a, to_.local = some a → isV6 a = isV6 to_.remote.address := by
  obtain ⟨-, -, family, -, _, sourced, from_⟩ := udpSplitEnds_source (udpSendEnds_taken found)
  intro a names
  rcases sourced.named_family names with same | ⟨-, same⟩
  · exact sameFamily_iff.mp same
  · cases from_ with
    | inCall is => obtain rfl := Option.some.inj (same.symm.trans is); exact sameFamily_iff.mp family
    | bound none_ | wildcard none_ => cases same.symm.trans none_

/-- A source that goes is the one the send asks for, or one the host may choose where the send leaves it to the host. -/
theorem asks_of_ends (stands : StandsWith o s n before m g r) (valid : AddressesHeld before.ifaceState.cx)
    (minted : handle.tag ≠ 0#u64) (log : r'.ipLog = m.ipLog)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ len = ok (.Ok (loc, check)))
    (goes : check = .Unspecified ∨ udpStackHolds before.ifaceState.stack loc = true) :
    g.asksSource handle to_ = some loc ∨
      g.asksSource handle to_ = none ∧ SourceFor s r' before.ifaceState.cx.addressing to_.remote.address (some loc) := by
  have asked := asked_family found
  obtain ⟨_, _, _, state⟩ := stands.reached.udp.carrier.rows
  have found := udpSendEnds_taken found
  have ends := udpSendEnds_of_run (state.checks slot row read) state.sources found
  obtain ⟨-, -, -, -, _, sourced, from_⟩ := udpSplitEnds_source found
  rw [asksSource_eq asked (udp_row_names stands minted selected.selected read).1
    (udp_row_permitted stands minted selected read)]
  cases sourced with
  | named own =>
    rw [own]
    cases from_ with
    | inCall names => exact .inl (by simp [show udpNamed to_ = _ from names])
    | bound none_ at_ => exact .inl (by simp [show udpNamed to_ = _ from none_, at_])
    | wildcard none_ at_ => simp [udpSourceLeft, show udpNamed to_ = _ from none_, at_] at own
  | chosen left picked =>
    cases from_ with
    | inCall names =>
      obtain rfl := Option.some.inj names
      exact .inr ⟨by simp [left], sourceFor_of_picked stands.reached valid stands.holds.ip log picked⟩
    | bound none_ | wildcard none_ => cases none_
  | nothing left =>
    -- The source is then unspecified, and one that goes is not, but by the permission.
    have zero : (toAddress loc).zero = true := by
      cases from_ with
      | inCall names =>
        have names : udpNamed to_ = some loc := names
        unfold udpSourceLeft at left
        rw [names] at left
        split at left <;> simp_all [UdpLayerTop.toAddress_v4_zero]
      | bound none_ at_ => simp [udpSourceLeft, show udpNamed to_ = none from none_, at_] at left
      | wildcard _ _ zero => rw [zero]; cases to_.remote.address <;> rfl
    rcases goes with off | holds
    · rcases ends.check with ⟨-, boot, names, rfl⟩ | plain
      · have four := asked _ names
        cases remote : to_.remote.address with
        | V6 => rw [remote] at four; cases four
        | V4 => simp [udpSourceLeft, udpNamed, names, remote, boot] at left
      · obtain rfl : check = .Unspecified := off
        rcases plain with is_ | ⟨is_, -⟩ <;> cases is_
    · exact nomatch zero.symm.trans (source_held holds).1

#print axioms asks_of_ends

end StackAccept
