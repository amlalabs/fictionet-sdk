import TcpLayer.Top.Answers.OpenCall
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.OpenedEntry
import TcpLayer.Top.Join.SynOnRecord

/-! # A SYN between the sockets of an active OPEN is on its record

`OpenQuiet log nm pair`: the log has the active OPEN of `nm` between the two sockets, no SYN between them waits to
go, and the remote address is no group. It is so right after the OPEN (`OpenQuiet.of_open`),
which TCP refuses while its ring owes the pair a SYN,ACK.

`dial_syn`: each SYN between the two sockets that goes down after it is a segment of `nm`, or the connection of `nm` is
over. After an ABORT the program may open the pair again under another name. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers
open fictionet_interface_streams.tcp (TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow}

/-- The IPv4 address is one host's: no multicast group, and not the limited broadcast address. -/
def Unicast4 (address : Address) : Prop :=
  ∀ a, address = .v4 a → a.toNat / 2 ^ 28 ≠ 14 ∧ a.toNat ≠ 2 ^ 32 - 1

/-- The log has the active OPEN of `nm` between the sockets of `pair`, and no SYN between them waits to go. -/
structure OpenQuiet (log : List TcpSettleEv) (nm : TcpName) (pair : Lookup.Pair Address) : Prop where
  opened : ∃ ends t b route, .conn (tcpNameId nm) ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
    .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈ toHostLog (project log)
  quiet : ∃ owed, owedState (project log) = some owed ∧
    ∀ sent ∈ (allOwed owed).map queuedSegment, ¬ SynBetween pair sent
  unicast : Unicast4 pair.remoteSocket.address
  port : pair.remoteSocket.port ≠ 0

/-- The two sockets that an active OPEN asks for. -/
def askedPair (la ra : fictionet_core.addresses.Address) (lp rp : U16) : Lookup.Pair Address :=
  ⟨⟨tcpToAddr la, .ofNat lp.val⟩, ⟨tcpToAddr ra, .ofNat rp.val⟩⟩

/-- RFC 9293 3.9.1.1, MUST-46: an active OPEN to a group is refused. -/
private theorem unicast_of_named {place : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {nm : TcpName} (said : ActiveSays laws s place la ra lp rp (.Named nm)) : Unicast4 (tcpToAddr ra) := by
  intro a there
  cases said with
  | @named net row _ _ _ one _ closed refusal =>
    cases ra <;> cases there
    cases la <;> simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq, reduceCtorEq] at one
    subst one
    unfold TcpEffect.openActiveRefusal TcpEffect.invalidRemote at refusal
    rw [show row.incarnation.state = .Closed from closed] at refusal
    dsimp only at refusal
    split at refusal
    · cases refusal
    · split at refusal
      · cases refusal
      · next single =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at single
        constructor <;> scalar_tac

/-- An active OPEN to no port is refused. -/
private theorem port_of_named {place : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {nm : TcpName} (said : ActiveSays laws s place la ra lp rp (.Named nm)) : UInt16.ofNat rp.val ≠ 0 := by
  cases said with
  | @named _ row _ _ _ _ _ closed refusal =>
    unfold TcpEffect.openActiveRefusal at refusal
    rw [show row.incarnation.state = .Closed from closed] at refusal
    dsimp only at refusal
    split at refusal
    · cases refusal
    · next some_ =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at some_
      intro none_
      have is : rp.val % 65536 = 0 := congrArg UInt16.toNat none_
      exact some_.1 (UScalar.eq_of_val_eq (by scalar_tac))

/-- **After an active OPEN** no SYN between its sockets waits. -/
theorem OpenQuiet.of_open {log es : List TcpSettleEv} {h : List LayerEvSettle} {now : U64} {place : Usize}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16} {data : Slice U8} {out : List U8} {nm : TcpName}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (log ++ es)
      (h ++ [.above (.call (.inl (.OpenActive place la lp ra rp, data))), .up (.answer (.inl (.Named nm, out)))]))
    (run : Tcp.host_call mem s now (.OpenActive place la lp ra rp) = ok (.Named nm, s')) :
    OpenQuiet (log ++ es) nm (askedPair la ra lp rp) := by
  obtain ⟨_, ends, opens, user, t, asked, reads, entry⟩ := opened_entry rel rel' (List.mem_singleton_self _)
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨-, _, base', -⟩ := rel'
  obtain ⟨said, -, named⟩ := call_open_active_says base.toRel run
  obtain ⟨net, one, none_⟩ := named nm rfl
  obtain ⟨_, reads', -⟩ := base'.witness
  refine ⟨?_, ?_, unicast_of_named said, port_of_named said⟩
  · obtain rfl : _ = (TcpHostCall.OpenActive place la lp ra rp, data) := by simpa using asked
    cases user <;> cases reads
    exact ⟨ends, t, _, _, by rw [project_append, toHostLog_append]; exact List.mem_append_right _ entry⟩
  · have := no_syn_queued reads' base'.host_queue.owed_match none_
    obtain ⟨here, there, -⟩ := TcpLayerTopHandshakeOpen.network_of_facts lp rp one
    rwa [show endsToPair ⟨net, lp, rp⟩ = askedPair la ra lp rp from congrArg₂ Lookup.Pair.mk here there] at this

/-- **A SYN that goes down after an active OPEN between its sockets** is on the record of the OPEN, or its connection is
over. -/
theorem dial_syn {past later : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s (past ++ later) h) {nm : TcpName}
    {pair : Lookup.Pair Address} (dialled : OpenQuiet past nm pair) {e : CallsEv Msg} (inside : e ∈ project later)
    (whole : ¬ IsRefused e) {sent : Address × Address × Bytes} (down : sent ∈ segmentsOf e.down)
    (syn : SynBetween pair sent) :
    (∃ x tx more, .conn (tcpNameId nm) x ∈ toHostLog (project (past ++ later)) ∧ x.ev = .entry (.sent tx more) ∧
      tx.seg.header = parseHeader sent.2.2) ∨
    ConnectionLog config key cookieKey deviceMtu (past ++ later) nm fun _ log => ended (proj (entries log)) = true := by
  obtain ⟨⟨_, _, _, _, opened⟩, ⟨_, before, quiet⟩, -⟩ := dialled
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have early := (List.getElem?_eq_some_iff.mp at_).1
  have at_ := (show (toHostLog (project (past ++ later)))[i]? = _ by
    rw [project_append, toHostLog_append, List.getElem?_append_left early]).trans at_
  obtain ⟨cs, c, reads, last, first, now⟩ := dial_now rel (·.headD 0) (fun _ _ => rfl) at_
  rcases now with over | ⟨-, -, held_⟩
  · exact .inr ⟨cs, c, c.log, mem_names_of_conn_mem (List.mem_of_getElem? at_), reads, last, first, over⟩
  · obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨_, after, -⟩ := base.host_queue.owed_match
    rw [project_append] at reads after held_ ⊢
    exact .inl (syn_on_record reads before after quiet (fun j far => by
      obtain ⟨named, tcbs⟩ := held_ j (early.trans_le far)
      exact ⟨named, tcbs ▸ List.mem_singleton_self _⟩) inside whole down syn)

#print axioms OpenQuiet.of_open
#print axioms dial_syn

end TcpTop
