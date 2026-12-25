import StackProofs.Top.Accept.UdpSendRefused

/-! # A datagram a UDP send queued is the one the program asked for

From the ends the native code found and the source it let go: the slot and the port of the socket, the source named or
bound, one the host has, the length an IP datagram takes, and the permission where it goes from 0.0.0.0
(`queuedAs_of_ends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r r' : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {loc : addresses.Address} {check : SourceCheck}

private theorem source_held {R MB : Usize} {st : Stack R MB} (holds : udpStackHolds st loc = true) :
    (toAddress loc).zero = true ∨ Stack.holds_source st loc = ok true := by
  unfold udpStackHolds at holds
  split at holds
  · rename_i zero; exact .inl zero
  · right
    cases run : Stack.holds_source st loc using Result.cases with
    | ret _ => rw [run, Result.match.ok] at holds; exact congrArg ok holds
    | vis _ _ => rw [run, Result.match.vis] at holds; cases holds
    | div => rw [run, Result.match.div] at holds; cases holds

theorem queuedAs_of_ends (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (log : r'.ipLog = m.ipLog) (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (found : udpSendEnds p.udp before.ifaceState.stack entry.df_mode row to_ len =
      ok (.Ok (loc, to_.remote.address, check)))
    (goes : udpSourceRefused before.ifaceState.stack row.bootstrap (loc, to_.remote.address, check) = ok false)
    {octets : List U8} (length : octets.length = len.val) :
    QueuedAs s r' (datagramOf ⟨slot, to_, row.port, octets, entry.hop_limit, entry.df_mode, loc, check⟩) g
      before.ifaceState.cx.addressing handle octets to_ := by
  obtain ⟨_, _, _, state⟩ := stands.reached.udp.carrier.rows
  have found := udpSendEnds_taken found
  have ends := udpSendEnds_of_run (state.checks slot row read) found
  have address := (udp_row_names stands minted selected.selected read).1
  have named := udpNamed_of_selected minted selected
  have options := (stands.program.udp handle entry named).options
  obtain ⟨-, -, -, family, fits, _, sourced, from_⟩ := udpSplitEnds_source found
  refine
    { port := udp_row_port stands minted selected read ends.srcPort
      dest := rfl
      data := rfl
      source := ?_
      held := ?_
      remote := ⟨?_, ends.dstPort, sameFamily_iff.mp family⟩
      long := ?_
      permitted := ?_
      hop := by rw [options]; rfl
      df := by rw [options]; rfl }
  · intro a asked
    change loc = a
    rw [← address] at asked
    cases sourced with
    | named =>
      cases from_ with
      | inCall is => simpa [is] using asked
      | bound none_ at_ => simpa [none_, at_] using asked
      | wildcard none_ at_ => simp [none_, at_] at asked
    | nothing none_ free | chosen none_ free => simp [none_, free] at asked
  · rcases udpSource_held goes with zero | holds
    · exact .inr (.inl (unspecified_check ends zero).2)
    · rcases source_held holds with zero | has
      · exact .inr (.inl (unspecified_iff.mpr zero))
      · rcases holdsSource_reads has with any_ | has
        · exact .inl (stands.settings.anyIp.trans any_)
        · exact .inr (.inr ((ipHas_iff stands.reached stands.holds.ip log _).mp has))
  · rcases ends.nonzero with ⟨_, -, _, is, some_⟩ | ⟨_, -, _, is, some_⟩ <;> rw [is] <;>
      exact fun zero => some_ (UScalar.eq_of_val_eq zero)
  · change _ + octets.length ≤ _
    rw [length]
    exact fits_of_interface stands.reached stands.holds
      (by cases is : to_.remote.address <;> rw [is] at fits <;> exact fits)
  · intro zero
    obtain rfl : check = .Unspecified := by cases check <;> first | rfl | cases zero
    obtain ⟨boot, -⟩ := unspecified_check ends rfl
    refine ⟨stands.permits handle ((stands.program.udps handle).mpr ⟨_, named⟩) slot selected.row row.port
      ⟨row, read, rfl, boot⟩, ?_⟩
    have boots := udpSource_boots goes rfl
    unfold UdpLayerRfc.bootSendOf at boots
    split at boots
    · rename_i remote_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at boots
      rw [show to_.remote.address = _ from remote_]
      exact ⟨rfl, congrArg UScalar.val boots.2⟩
    · cases boots

#print axioms queuedAs_of_ends

end StackAccept
