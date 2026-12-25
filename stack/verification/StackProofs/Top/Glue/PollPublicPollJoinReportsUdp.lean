import StackProofs.Top.Glue.PollPublicPollJoinReports
import StackProofs.Top.Glue.PollStackSizesCopied
import StackProofs.Top.Glue.SliceEntryWritten
import StackProofs.Top.Glue.SocketUdpDrains
import UdpLayer.Effect.Pull

/-! # The entries after UDP's reports are noted

A refusal that a pull hands up is written in the entry of its row, if a handle names it. The program reads there what
the rules say of the reports (`errorsOn`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim (Ab)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.UdpTable} {mtu : Nat} {items : List PublicUdpHistoryItem}

/-- A pull hands up no ICMP message. Those come up as they arrive. -/
theorem udp_pull_no_icmp {X M P R AD : Type} (mem : fictionet_layer_udp.memory.Memory X M P R AD) {s next now row sent error}
    (run : (udpLayerTakes mem).pull s now = ok (.Up (.Icmp row sent error), next)) : False := by
  generalize answer : layer.Pulled.Up _ = pulled at run
  cases UdpLayerSim.pulls_of_pull mem run with
  | judged _ _ _ _ verdict =>
    cases verdict with
    | checked => unfold UdpLayerSim.answerOf at answer; split at answer <;> cases answer
    | _ => cases answer
  | _ => cases answer

theorem UdpErrorsKept.of_entries (same : after.entries = before.entries)
    (silent : ∀ slot, StackAccept.errorsOn mtu slot items = []) : UdpErrorsKept mtu before after items :=
  fun old read => ⟨old, by rw [same]; exact read, fun slot e here _ => by rw [silent]; exact here⟩

/-- One error noted for `row`. -/
theorem UdpErrorsKept.noted {row : Usize} {error : sockets.udp.UdpError}
    (run : sockets.udp.UdpSockets.note_error p.udp before row error = ok after)
    (told : ∀ slot, StackAccept.errorsOn mtu slot items = if row = slot then [error] else []) :
    UdpErrorsKept mtu before after items := by
  obtain ⟨_, _, read, wrote, kept⟩ := socket_note_error_eq p.udp p.storage.udpEntries before row error
  obtain rfl := Library.ok_inj (wrote.symm.trans run)
  intro old readOld
  obtain rfl := Library.ok_inj (read.symm.trans readOld)
  refine ⟨_, kept, fun slot e here named => ?_⟩
  rw [slice_set_opt_map, here, told]
  by_cases same : row = slot
  · simp [same, named]
  · simp only [same, ↓reduceIte, Option.map_some]; rfl

/-- The longest datagram UDP sends with these sizes is the longest the rules let through. -/
theorem udpLongest_eq {sizes : Usize × Usize} (at_ : PayloadsAt mtu sizes) (remote : addresses.Address) :
    (udpLongest sizes remote).val = StackAccept.longestTo mtu remote := by
  obtain ⟨four, six⟩ := at_
  have top4 := UdpLayerSend.length4_val
  have top6 := UdpLayerSend.length6_val
  cases remote with
  | V4 _ => unfold udpLongest StackAccept.longestTo; dsimp only; split <;> scalar_tac
  | V6 _ =>
    unfold udpLongest StackAccept.longestTo
    dsimp only
    split at six <;> split <;> simp only [*] <;> scalar_tac

theorem udpUnsentError_eq {sizes : Usize × Usize} (at_ : PayloadsAt mtu sizes) (remote : addresses.Address) (why) :
    udpUnsentError sizes remote why = .Refused (StackAccept.unsentError mtu why remote) := by
  cases why with
  | DoesNotFit =>
    refine congrArg (fun length => sockets.udp.UdpError.Refused (.TooLarge length)) (UScalar.eq_of_val_eq ?_)
    rw [UScalar.cast_val_eq, udpLongest_eq at_]
    exact (BitVec.toNat_ofNat ..).symm
  | _ => rfl

private theorem one_noted {sizes : Usize × Usize} (at_ : PayloadsAt mtu sizes) {report : Ab}
    (pulled : ∀ row sent error, report ≠ .Icmp row sent error)
    (run : udpNoted p.udp before (udpReportNotes sizes [report]) = ok after) :
    UdpErrorsKept mtu before after [.up (.record report)] := by
  have quiet (none_ : udpReportNotes sizes [report] = [])
      (silent : ∀ slot, StackAccept.errorsOn mtu slot [.up (.record report)] = []) :
      UdpErrorsKept mtu before after [.up (.record report)] := by
    rw [none_] at run; cases Library.ok_inj run; exact .of_entries rfl silent
  cases report with
  | Icmp => exact absurd rfl (pulled _ _ _)
  | IpResult row result =>
    cases row with
    | none => exact quiet rfl fun _ => rfl
    | some row =>
      cases result with
      | Refused why =>
        refine .noted ((udpNoted_one before row _).symm.trans run) fun slot => ?_
        by_cases same : row = slot <;> cases why <;> 
          simp [StackAccept.errorsOn, same, udpRefusalError,
            fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6]
      | _ => exact quiet rfl fun _ => rfl
  | Unsent row why remote =>
    refine .noted ((udpNoted_one before row _).symm.trans run) fun slot => ?_
    rw [udpUnsentError_eq at_]
    by_cases same : row = slot <;> simp [StackAccept.errorsOn, same]
  | _ => exact quiet rfl fun _ => rfl

/-- What pulls handed up is noted in the entries, at the payload sizes UDP had. -/
theorem UdpErrorsKept.pulled {now : U64} {start out} {reports : List Ab}
    (pulls : UdpPulls p.udp.fictionet_layer_udpmemoryMemoryInst now start reports out)
    (noted : UdpSetAfter p.udp before after out reports) (sizes : PayloadsAt mtu (udpSizes out)) :
    UdpErrorsKept mtu before after (reports.map fun report => .up (.record report)) := by
  have plain : ∀ row sent error, .Icmp row sent error ∉ reports := by
    intro row sent error
    clear noted sizes
    induction pulls with
    | nil _ => exact List.not_mem_nil
    | cons pull _ ih =>
      refine fun here => (List.mem_append.mp here).elim (fun here => ?_) ih
      unfold pulledReports at here
      split at here
      · obtain rfl := List.mem_singleton.mp here
        exact udp_pull_no_icmp _ pull
      · cases here
  suffices all : ∀ (reports : List Ab) (a b : p.UdpTable), udpNoted p.udp a (udpReportNotes (udpSizes out) reports) = ok b →
      (∀ row sent error, .Icmp row sent error ∉ reports) →
      UdpErrorsKept mtu a b (reports.map fun report => .up (.record report)) from
    all reports { before with udp := out } after noted.run plain
  intro reports
  induction reports with
  | nil => intro a b run _; cases Library.ok_inj run; exact .of_entries rfl fun _ => rfl
  | cons report rest ih =>
    intro a b run plain
    rw [← List.singleton_append, udpReportNotes_append, udpNoted_append] at run
    obtain ⟨mid, one, run⟩ := Library.bind_ok_inv run
    exact (one_noted sizes (fun row sent error same => plain row sent error (same ▸ List.mem_cons_self)) one).trans
      (ih mid b run fun row sent error here => plain row sent error (List.mem_cons_of_mem _ here))

end StackGlue.Poll
