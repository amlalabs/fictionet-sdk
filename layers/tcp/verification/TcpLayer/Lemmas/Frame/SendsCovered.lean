import TcpLayer.Inv.TopInv.SendsCovered
import TcpLayer.Inv.TopInv.OneWay
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpProtoSpec.SendStream
import RfcFormTcpUniqAcks

/-! # What a row's step sends answers every ACK it owes, and every segment PAWS refused is answered

`covers_of_match` is the frame of `SendsCovered` for the last log of a row: in a step in which nothing
arrives each segment acknowledges RCV.NXT, and the ACKs owed before it are at most the row's RCV.NXT
(`RowMatchesInc.owed_sync`, `rcv_sync`); a step that sends nothing but resets changes nothing.
`refusals_kept` reads `RefusalKept` off the rows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrameSends

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {deviceMtu : Aeneas.Std.U32} {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {net : Network} {cfg : LocalConfig}

/-- Every ACK a row owes is at most the RCV.NXT of its log. -/
theorem owed_ack_below (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (live : row.state ≠ .Closed)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    {n : UInt32} (owed : Reply.ack n ∈ owedReplies inc.agreed inc.proto) :
    (peerSyn inc.proto).isSome = true ∧
      ∃ q, receiveState inc.agreed inc.proto = some q ∧ le32 n q.next = true := by
  have seen : (peerSyn inc.proto).isSome = true := by
    cases first : peerSyn inc.proto with
    | some _ => rfl
    | none =>
      obtain ⟨_, reset⟩ := TcpLayerTopHandshakeSynSentOwed.owedReplies_rst_of_peerSyn_none net cfg
        inc.agreed inc.proto events first _ owed
      cases reset
  have tuple : HasFourTuple row.state := by
    cases state : row.state with
    | Closed => exact live state
    | Listen =>
      rw [(matched.listen_sync state).2.2.1] at seen
      cases seen
    | _ => trivial
  have past : row.state ≠ .SynSent := by
    intro state
    have phase_ := matched.phase_eq
    simp only [rowPhase, state] at phase_
    split at phase_
    · exact (phase_after_peerSyn seen).2 phase_
    · exact (phase_after_peerSyn seen).1 phase_
  obtain ⟨q, received, next, _⟩ := matched.rcv_sync tuple past
  refine ⟨seen, q, received, ?_⟩
  rcases matched.owed_sync tuple _ owed with ⟨m, same, _, le, _⟩ | ⟨other, _⟩ | ⟨other, _⟩
  · cases same
    rw [next]; exact le
  · cases other
  · cases other

/-- The frame of a row's step: nothing arrives in it, or it sends nothing but resets. -/
theorem covers_of_match (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (live : row.state ≠ .Closed) {es : List Event}
    (events : ∀ pe ∈ withPrefix (inc.proto ++ es), EventOk net cfg inc.agreed pe)
    (kind : (∀ e ∈ es, e.rx? = none) ∨ OnlyResets es)
    (covers : SendsCover inc.agreed inc.proto) : SendsCover inc.agreed (inc.proto ++ es) := by
  rcases kind with sends | resets
  · exact covers.append_sends events
      (fun _ owed => owed_ack_below matched live
        (fun pe member => events pe (TcpProtoSpec.SendStream.withPrefix_append_mem member)) owed) sends
  · exact covers.append_resets resets

/-- Before the peer's <SYN> no ACK is owed, whatever is agreed. -/
theorem covers_of_no_peerSyn {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (none_ : peerSyn p = none) :
    SendsCover a p := by
  intro j t _ _ n owed
  have split : p.take j ++ p.drop j = p := List.take_append_drop j p
  have before : peerSyn (p.take j) = none := by
    cases first : peerSyn (p.take j) with
    | none => rfl
    | some r =>
      have := Uniq.peerSyn_isSome_mono (p.take j) (p.drop j) (by rw [first]; rfl)
      rw [split, none_] at this
      cases this
  obtain ⟨_, reset⟩ := TcpLayerTopHandshakeSynSentOwed.owedReplies_rst_of_peerSyn_none net cfg a
    (p.take j) (fun pe member => events pe (by
      rw [← split]; exact TcpProtoSpec.SendStream.withPrefix_append_mem member)) before _ owed
  cases reset

/-- **The arrival of a segment**: the log grows and sends nothing but resets; once the peer's <SYN> was
processed the new agreed values read the old log as before. -/
theorem covers_of_arrival {a a' : Agreed} {p added : List Event} (covers : SendsCover a p)
    (events : ∀ pe ∈ withPrefix (p ++ added), EventOk net cfg a' pe)
    (kept : (peerSyn p).isSome = true → TcpLayerTopAgreedSameBase.Same a a' p)
    (quiet : added.any plainSend = false) : SendsCover a' (p ++ added) := by
  refine SendsCover.append_quiet ?_ quiet
  cases first : peerSyn p with
  | none =>
    exact covers_of_no_peerSyn
      (fun pe member => events pe (TcpProtoSpec.SendStream.withPrefix_append_mem member)) first
  | some _ =>
    refine covers.congr fun j => (TcpLayerTopAgreedSameEventCommon.owedReplies_agreed a a' ?_).symm
    have same := kept (by rw [first]; rfl)
    rw [← List.take_append_drop j p] at same
    exact TcpLayerTopAgreedSameBase.same_append_left same

/-- The events of a record's log in the host's reading meet the rules. -/
theorem events_of_reads {loc : Std.Array U8 32#usize → LocalConfig} {key : Std.Array U8 32#usize} {start : Nat}
    {ecfg : EndpointConfig} {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {tags}
    (reads : HostReads loc key start ecfg L cs tags) (named : nm ∈ names L) (member : inc ∈ cs nm) :
    ∃ net cfg, ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe := by
  obtain ⟨net, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  exact ⟨net, _, trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2⟩

/-- **The step of one row**: its last log grows by events that go one way. -/
theorem sendsCovered_step {loc : Std.Array U8 32#usize → LocalConfig} {key : Std.Array U8 32#usize} {start : Nat}
    {ecfg : EndpointConfig} {tags} {l' : List (CallsEv Msg)} {cs cs' : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {inc' : Inc Msg} {added : List Event}
    (covered : SendsCovered cs l)
    (reads : HostReads loc key start ecfg (toHostLog l') cs' tags)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (live : row.state ≠ .Closed)
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (agreed : inc'.agreed = inc.agreed) (grown : inc'.proto = inc.proto ++ added)
    (way : OneWay added := by first | exact .inl rfl | exact .inr rfl | assumption) :
    SendsCovered cs' l' := by
  by_cases named : nm ∈ names (toHostLog l')
  · refine covered.last namesBack before after other fun old => ?_
    obtain ⟨net, _, events⟩ := events_of_reads reads named (inc := inc') (by rw [after]; simp)
    rw [grown, agreed] at events ⊢
    exact covers_of_match matched live events way.kind old
  · intro n member c found
    have different : n ≠ nm := fun eq => named (eq ▸ member)
    rw [other n different (namesBack n member)] at found
    exact covered n (namesBack n member) c found

/-- Every segment PAWS refused and TCP answers got its answer or it is owed, in every incarnation: a row
holds the last one, with no reset about to end it (`not_awaiting_rst`, `not_pending_abort`), and the
others have ended. -/
theorem refusals_kept {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (covered : SendsCovered cs l)
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe) :
    RefusalKept inc.agreed inc.proto := by
  refine refusalKept_of_covers events (covered nm named inc member) ?_
  by_cases owns : ActiveRowOwns deviceMtu mem laws s l nm inc
  · obtain ⟨_, _, _, _, _, matched⟩ := owns
    exact .inr ⟨matched.not_awaiting_rst, matched.not_pending_abort⟩
  · exact .inl (rows.closed_inc_ended nm named inc member owns).1

end TcpLayerTopFrameSends
