import TcpLayer.Top.Answers.OpenCall
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Top.Calls.OpenedEntry
import TcpLayer.Top.Join.SynOnRecord

/-! # A SYN between the sockets of an active OPEN is on its record

`OpenQuiet log nm pair`: the log has the active OPEN of `nm` between the two sockets, and no SYN between them waits to
go. It is so right after the OPEN (`OpenQuiet.of_open`), which TCP refuses while its ring owes the pair a segment.

`dial_syn`: each SYN between the two sockets that goes down after it is a segment of `nm`, or the connection of `nm` is
over. After an ABORT the program may open the pair again under another name. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers
open fictionet_interface_streams.tcp (TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow}

/-- The log has the active OPEN of `nm` between the sockets of `pair`, and no SYN between them waits to go. -/
structure OpenQuiet (log : List TcpSettleEv) (nm : TcpName) (pair : Lookup.Pair Address) : Prop where
  opened : ∃ ends t b route, .conn (tcpNameId nm) ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
    .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈ toHostLog (project log)
  quiet : ∃ owed, owedState (project log) = some owed ∧
    ∀ sent ∈ (allOwed owed).map queuedSegment, ¬ SynBetween pair sent

/-- The two sockets that an active OPEN asks for. -/
def askedPair (la ra : fictionet_core.addresses.Address) (lp rp : U16) : Lookup.Pair Address :=
  ⟨⟨tcpToAddr la, .ofNat lp.val⟩, ⟨tcpToAddr ra, .ofNat rp.val⟩⟩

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
  obtain ⟨net, one, none_⟩ := (call_open_active_says base.toRel run).2.2 nm rfl
  obtain ⟨_, reads', -⟩ := base'.witness
  constructor
  · obtain rfl : _ = (TcpHostCall.OpenActive place la lp ra rp, data) := by simpa using asked
    cases user <;> cases reads
    exact ⟨ends, t, _, _, by rw [project_append, toHostLog_append]; exact List.mem_append_right _ entry⟩
  · have := no_syn_queued reads' base'.host_queue.owed_match none_
    obtain ⟨here, there, -⟩ := TcpLayerTopHandshakeOpen.network_of_facts lp rp one
    rwa [show endsToPair ⟨net, lp, rp⟩ = askedPair la ra lp rp from congrArg₂ Lookup.Pair.mk here there] at this

/-- **A SYN that goes down after an active OPEN between its sockets** is on the record of the OPEN, or its connection is
over. For `option` a function that gives the first of the values. -/
theorem dial_syn {past later : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s (past ++ later) h) {nm : TcpName}
    {pair : Lookup.Pair Address} (dialled : OpenQuiet past nm pair) (option : List Nat → Nat)
    (first : ∀ v vs, option (v :: vs) = v) {e : CallsEv Msg} (inside : e ∈ project later) (whole : ¬ IsPathLimited e)
    {sent : Address × Address × Bytes} (down : sent ∈ segmentsOf e.down) (syn : SynBetween pair sent) :
    (∃ x tx more, .conn (tcpNameId nm) x ∈ toHostLog (project (past ++ later)) ∧ x.ev = .entry (.sent tx more) ∧
      tx.seg.header = parseHeader sent.2.2) ∨
    ∃ cs c, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project (past ++ later))) cs (tcpCookieTags cookieKey) ∧
      current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project (past ++ later)))).length =
        some (c, c.log) ∧
      (∀ syn rest, peerSyns c.proto = syn :: rest →
        (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
        (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (option syn.wsValues))) ∧ ended c.proto = true := by
  obtain ⟨⟨_, _, _, _, opened⟩, _, before, quiet⟩ := dialled
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have early := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨cs, c, reads, last, options, now⟩ := dial_now rel option first (i := i) (by
    rw [project_append, toHostLog_append, List.getElem?_append_left early]; exact at_)
  rcases now with over | ⟨-, -, held_⟩
  · exact .inr ⟨cs, c, reads, last, options, over⟩
  · obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨_, after, -⟩ := base.host_queue.owed_match
    rw [project_append] at reads after held_ ⊢
    exact .inl (syn_on_record reads before after quiet (fun j far => by
      obtain ⟨named, tcbs⟩ := held_ j (early.trans_le far)
      exact ⟨named, tcbs ▸ List.mem_singleton_self _⟩) inside whole down syn)

#print axioms OpenQuiet.of_open
#print axioms dial_syn

end TcpTop
