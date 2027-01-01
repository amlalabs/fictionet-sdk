import StackProofs.Top.Accept.LocalEndStand
import StackProofs.Top.Accept.UdpSendSizes
import StackProofs.Top.Accept.UdpSendNames
import StackProofs.Top.Accept.WayOfSend
import StackProofs.Top.Glue.UdpEndsNow

/-! # A datagram a UDP send queued is the one the program asked for

From the ends the native code found and the source it let go: the slot and the port of the socket, the source named or
bound, one the host has, the length an IP datagram takes, and the permission where it goes from 0.0.0.0
(`queuedAs_of_ends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerRfc (toAddress)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r r' : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {loc : addresses.Address} {check : SourceCheck}

theorem queuedAs_of_ends (stands : StandsWith o s n before m g r)
    (valid : AddressesHeld before.ifaceState.cx) (minted : handle.tag ≠ 0#u64)
    (log : r'.ipLog = m.ipLog) (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ len =
      ok (.Ok (loc, check)))
    (goes : udpMayGo before.ifaceState.stack row.bootstrap to_.remote.address (loc, check) = ok true)
    {octets options data : List U8} {count : fictionet_interface_datagrams.Leading} (length : octets.length = len.val)
    (fit : UdpOptionsFit to_.remote.address count octets.length) (parts : octets = options ++ data)
    (front : options.length = count.len.val) :
    QueuedAs s r' (datagramOf (publicUdpSendOf slot row entry to_ octets count loc check fit)) g
      before.ifaceState.cx.asked before.ifaceState.stack.last_now.val handle options data to_ := by
  have asked := asked_family found
  have asks := asks_of_ends stands valid minted log selected read found (udpMayGo_held goes)
  have permitted := udp_row_permitted stands minted selected read
  obtain ⟨_, _, _, state⟩ := stands.reached.udp.carrier.rows
  have options_ : octets.take count.len.val = options := by rw [parts, List.take_left' front]
  have data_ : octets.drop count.len.val = data := by rw [parts, List.drop_left' front]
  have found := udpSendEnds_taken found
  have ends := udpSendEnds_of_run (state.checks slot row read) state.sources found
  have asked_ := (stands.program.udp handle entry (udpNamed_of_selected minted selected)).options
  obtain ⟨-, -, family, fits, -⟩ := udpSplitEnds_source found
  refine
    { port := udp_row_port stands minted selected read ends.srcPort
      dest := rfl
      data := data_
      options := options_
      options4 := fun six => by
        cases at_ : to_.remote.address with
        | V4 => rw [at_] at six; cases six
        | V6 => exact List.eq_nil_of_length_eq_zero (front.trans (congrArg UScalar.val (fit.v4 _ at_)))
      source := fun a is => asks.elim (fun same => Option.some.inj (same.symm.trans is)) (nomatch ·.1.symm.trans is)
      family := asked
      chosen := fun _ none_ => asks.elim (nomatch ·.symm.trans none_) And.right
      held := ?_
      remote := ⟨?_, ends.dstPort, sameFamily_iff.mp family⟩
      way := ?_
      long := ?_
      permitted := ?_
      hop := by rw [asked_]; rfl
      df := by rw [asked_]; rfl }
  · rcases udpMayGo_held goes with zero | holds
    · exact .inr (.inl (unspecified_check ends zero).2)
    · rcases holdsSource_reads (source_held holds).2 with any_ | has
      · exact .inl (stands.settings.anyIp.trans any_)
      · exact .inr (.inr ((ipHas_iff stands.reached stands.holds log _).mp has))
  · exact remoteGiven_iff.mp (udpSplitEnds_remote found)
  · have same := sameFamily_iff.mp family
    have reaches : reachesOf before loc to_.remote.address = true := by
      rcases udpMayGo_way goes with zero | ⟨holds, way⟩
      · exact reaches_everyone (udpMayGo_boots goes zero)
      · exact reaches_of_way stands.reached same holds way
    exact (hop_iff_reaches stands.reached stands.holds log same).imp fun _ is => is.imp_right (·.mpr reaches)
  · change _ + (octets.take _).length + (octets.drop _).length ≤ _
    rw [Nat.add_assoc, ← List.length_append, List.take_append_drop, length]
    exact fits_of_most (by cases is : to_.remote.address <;> rw [is] at fits <;> exact fits)
  · intro zero
    obtain rfl : check = .Unspecified := by cases check <;> first | rfl | cases zero
    obtain ⟨boot, -⟩ := unspecified_check ends rfl
    refine ⟨permitted.mpr boot, ?_⟩
    have boots := udpMayGo_boots goes rfl
    unfold UdpLayerRfc.bootSendOf at boots
    split at boots
    · rename_i remote_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at boots
      rw [show to_.remote.address = _ from remote_]
      exact ⟨rfl, congrArg UScalar.val boots.2⟩
    · cases boots

#print axioms queuedAs_of_ends

end StackAccept
