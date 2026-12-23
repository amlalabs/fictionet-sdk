import LayerTcpAcceptance.CallAnswers
import LayerTcpAcceptance.SettleAnswer
import TcpLayer.Lemmas.Cookie.Advertised
import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Answers.Open
import TcpLayer.Top.Join.NamesKept
import TcpLayer.Top.Join.RecordEveryReading

/-! # What an OPEN answers, in every reading of the log

The row of a place says whether the place is in LISTEN, holds a connection or has no room, and the other rows
and the ring of resets say whether the pair is taken or waits for a reply. Each is the same in every reading
of the log, so the causes of `PassiveSays` and `ActiveSays` are those of `OpenAnswer`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerAnswers TcpLayerStepClock
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeOpen
open fictionet_interface_streams.tcp (TcpError TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {hBase : List LayerEv}
  {cs own : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}

/-- The last of the host's names was given exactly when its generation is the last. -/
theorem lastName_iff (rows : RowsInv mem laws config key cookieKey deviceMtu s own (project l)) :
    (∃ nm ∈ names (toHostLog (project l)), nm % 2 ^ 64 = 2 ^ 64 - 1) ↔
      s.generation = core.num.U64.MAX := by
  have mod (who : fictionet_interface_streams.tcp.TcpName) :
      tcpNameId who % 2 ^ 64 = who.generation.val := by
    have small : who.generation.val < 2 ^ 64 := who.generation.hBounds
    unfold tcpNameId
    omega
  constructor
  · rintro ⟨nm, named, last⟩
    obtain ⟨who, rfl, -, below⟩ := rows.names_given nm named
    rw [mod] at last
    have small : s.generation.val < 2 ^ 64 := s.generation.hBounds
    refine UScalar.eq_of_val_eq ?_
    change s.generation.val = 2 ^ 64 - 1
    omega
  · intro last
    obtain ⟨i, given⟩ := rows.gen_given (by rw [last]; decide)
    refine ⟨_, given, ?_⟩
    rw [mod, last]
    rfl

section Place

variable (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
  (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (project l)) cs (tcpCookieTags cookieKey))

include rel

include reads

/-- A place is in LISTEN, or has a connection, exactly when its row does. -/
theorem place_iff
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    (PlaceListens cs l at_.val ↔ row.state = .Listen) ∧
      (PlaceConnected cs l at_.val ↔ HasFourTuple row.state) := by
  obtain ⟨own, ownReads, rows, -, -⟩ := rel.witness
  have slot : SlotSome mem s at_ row :=
    slotSome_of_read laws (rows.count_ok.imp fun _ found => found.1) read
  have every {nm : Nat} (named : nm ∈ names (toHostLog (project l))) :=
    recordAt_same_reading rel ownReads rows reads named
  have mine {i : Usize} {found : conn.Conn Bf Rn} (seen : SlotSome mem s i found)
      (place : nameRow (slotRecordId i found) = at_.val) : found = row := by
    obtain ⟨_, _, _, there⟩ := seen
    rw [slotRecordId_row] at place
    obtain rfl := UScalar.eq_of_val_eq place
    exact Option.some.inj (Library.ok_inj (there.symm.trans read))
  constructor <;> constructor
  · rintro ⟨nm, named, place, holds⟩
    rw [every named] at holds
    rcases recordAt_of_mem_names ownReads rows named with
      nothing | ⟨i, found, seen, rfl, state, -⟩ | ⟨i, found, seen, rfl, -, one⟩
    · rw [nothing] at holds; exact (holds rfl).elim
    · rw [← mine seen place]; exact state
    · rw [one] at holds; exact (holds rfl).elim
  · intro state
    obtain ⟨-, _, -, matched, -⟩ := (rows.slot_wf at_ row slot).listener state
    refine ⟨_, matched.in_names, slotRecordId_row .., ?_⟩
    rw [every matched.in_names, recordAt_listen ownReads rows slot state]
    exact nofun
  · rintro ⟨nm, named, place, holds⟩
    rw [every named] at holds
    rcases recordAt_of_mem_names ownReads rows named with
      nothing | ⟨i, found, seen, rfl, -, one⟩ | ⟨i, found, seen, rfl, four, -⟩
    · rw [nothing] at holds; exact (holds rfl).elim
    · rw [one] at holds; exact (holds rfl).elim
    · rw [← mine seen place]; exact four
  · intro four
    obtain ⟨_, -, matched, -⟩ := slot_tcb_inc rows slot four
    refine ⟨_, matched.in_names, slotRecordId_row .., ?_⟩
    rw [every matched.in_names, recordAt_tcb ownReads rows slot four]
    exact nofun

/-- The pair of `ends` is taken, in every reading, exactly when a row holds a connection of it. -/
theorem held_iff (ends : conn.Ends) :
    endsToPair ends ∈ (held cs (toHostLog (project l))).tcbs ↔
      ∃ i row, SlotSome mem s i row ∧ HasFourTuple row.state ∧ row.ends = ends := by
  obtain ⟨own, ownReads, rows, -, -⟩ := rel.witness
  rw [held_eq_of_recordAt fun _ named => recordAt_same_reading rel ownReads rows reads named,
    mem_held_tcbs_iff ownReads rows]
  exact ⟨fun ⟨i, row, slot, four, same⟩ => ⟨i, row, slot, four, endsToPair_inj same⟩,
    fun ⟨i, row, slot, four, same⟩ => ⟨i, row, slot, four, same ▸ rfl⟩⟩

omit reads

/-- A place with a row has no room exactly when its row cannot be opened. -/
theorem noRoom_iff {ring : Slice Owed}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (taken : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring) :
    NoRoom true ring.val.length l at_.val ↔ ¬ CanReopen laws s row := by
  obtain ⟨own, -, rows, -, -⟩ := rel.witness
  have size : ((owedLaw laws).view s.owed).length = ring.val.length := by
    obtain rfl := Library.ok_inj (((owedLaw laws).as_ref s.owed).symm.trans taken)
    rfl
  unfold NoRoom CanReopen
  rw [reportWaits_iff rel read, resetStuck_iff rel read, lastName_iff rows, size]
  constructor
  · rintro (none_ | told | ⟨owes, full⟩ | last) ⟨more, quiet, room⟩
    · cases none_
    · rw [quiet] at told; cases told
    · exact Nat.not_lt.mpr full (room owes)
    · exact more last
  · intro no
    by_contra room
    rw [not_or, not_or, not_or] at room
    exact no ⟨room.2.2.2, Bool.eq_false_iff.mpr room.2.1,
      fun owes => Nat.not_le.mp fun full => room.2.2.1 ⟨owes, full⟩⟩

/-- The ring holds a reset of `ends` exactly when a reply waits for the pair. -/
theorem replyWaits_iff (ends : conn.Ends) : ReplyWaits l (endsToPair ends) ↔ ResetQueued laws s ends := by
  obtain ⟨own, ownReads, -⟩ := rel.witness
  exact (owedFor_iff_queued ownReads rel.host_queue.owed_match ends).symm

end Place

/-- The refusal of an active OPEN names its cause. -/
theorem refusal_cause {ends : conn.Ends} {e : user.CallError} {told : TcpError}
    (refusal : TcpEffect.openActiveRefusal row ends = some e) (error : tcp_error_of e = ok told) :
    (told = .RemoteSocketUnspecified ∧
        (ends.remote_port = 0#u16 ∨ (netOf ends.network).remoteUnspecified = true)) ∨
      (told = .InvalidRemote ∧ (netOf ends.network).remoteGroup = true) ∨
      (told = .ConnectionAlreadyExists ∧ HasFourTuple row.state) := by
  have unspecified : TcpEffect.unspecifiedRemote ends.network = (netOf ends.network).remoteUnspecified :=
    Result.ok_injective ((TcpEffect.unspecified_remote_eq _).symm.trans
      (TcpLayerTopHandshakeTrace.unspecified_remote_eq _))
  have invalid : TcpEffect.invalidRemote ends.network = (netOf ends.network).remoteGroup := by
    refine Result.ok_injective ((TcpEffect.invalid_remote_eq _).symm.trans ?_)
    rw [TcpLayerUser.invalid_remote_eq]
    cases ends.network <;> rfl
  rw [TcpEffect.tcp_error_of_eq] at error
  unfold TcpEffect.openActiveRefusal at refusal
  rw [unspecified, invalid] at refusal
  cases state : row.incarnation.state <;> rw [state] at refusal <;> dsimp only at refusal
  case Closed | Listen =>
    split at refusal
    · rename_i none_
      obtain rfl := Option.some.inj refusal
      obtain rfl := Library.ok_inj error
      exact .inl ⟨rfl, by simpa using none_⟩
    · split at refusal
      · rename_i group
        obtain rfl := Option.some.inj refusal
        obtain rfl := Library.ok_inj error
        exact .inr (.inl ⟨rfl, group⟩)
      · cases refusal
  all_goals
    obtain rfl := Option.some.inj refusal
    obtain rfl := Library.ok_inj error
    refine .inr (.inr ⟨rfl, ?_⟩)
    change HasFourTuple row.incarnation.state
    rw [state]
    trivial

section Answers

variable {answer : TcpHostAnswer} {ring : Slice Owed} {filled : Usize → Bool}
  (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
  (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (project l)) cs (tcpCookieTags cookieKey))
  (present : ∃ found, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok found ∧
    filled at_ = found.isSome)
  (taken : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring)

include rel reads present taken

/-- A passive OPEN gives a name of its place when nothing refuses it, and else an error with its cause. -/
theorem passive_answer (said : PassiveSays laws s at_ answer) :
    OpenAnswer at_ (PassiveCause cs (filled at_) ring.val.length l at_.val) answer := by
  obtain ⟨found, holds, full⟩ := present
  have seen {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
      filled at_ = true := by
    rw [full, Library.ok_inj (holds.symm.trans read)]; rfl
  cases said with
  | vacant none_ => exact .room (.inl (by rw [full, Library.ok_inj (holds.symm.trans none_)]; rfl))
  | listens read state => exact .listens ((place_iff rel reads read).1.mpr state)
  | connected read four => exact .connected ((place_iff rel reads read).2.mpr four)
  | busy read no => exact .room (by rw [seen read]; exact (noRoom_iff rel read taken).mpr no)
  | named read closed can =>
    refine ⟨rfl, fun why cause => ?_⟩
    cases cause with
    | listens here => have state := (place_iff rel reads read).1.mp here; rw [closed] at state; cases state
    | connected here => have four := (place_iff rel reads read).2.mp here; rw [closed] at four; exact four
    | room no => rw [seen read] at no; exact (noRoom_iff rel read taken).mp no can

/-- An active OPEN gives a name of its place when nothing refuses it, and else an error with its cause. -/
theorem active_answer {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    (said : ActiveSays laws s at_ la ra lp rp answer) :
    OpenAnswer at_ (ActiveCause cs (filled at_) ring.val.length l at_.val
      ⟨⟨tcpToAddr la, UInt16.ofNat lp.val⟩, ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩⟩) answer := by
  obtain ⟨found, holds, full⟩ := present
  have seen {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
      filled at_ = true := by
    rw [full, Library.ok_inj (holds.symm.trans read)]; rfl
  have pair {net : fictionet_proto_tcp.segment.Network} (one : network_of la ra = ok (some net)) :
      endsToPair ⟨net, lp, rp⟩ = ⟨⟨tcpToAddr la, UInt16.ofNat lp.val⟩, ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩⟩ :=
    have facts := network_of_facts lp rp one
    congrArg₂ Lookup.Pair.mk facts.1 facts.2.1
  have net_ {net : fictionet_proto_tcp.segment.Network} (one : network_of la ra = ok (some net)) :
      network ⟨⟨tcpToAddr la, UInt16.ofNat lp.val⟩, ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩⟩ = some (netOf net) :=
    pair one ▸ (network_of_facts lp rp one).2.2.1
  cases said with
  | versions mixed =>
    refine .versions ?_
    cases la <;> cases ra <;> first | rfl | simp [TcpEffect.network_of_eq, lift, bind_ok] at mixed
  | vacant none_ => exact .room (.inl (by rw [full, Library.ok_inj (holds.symm.trans none_)]; rfl))
  | taken one elsewhere =>
    obtain ⟨i, row, -, slot, four, same⟩ := elsewhere
    exact .taken (pair one ▸ (held_iff rel reads _).mpr ⟨i, row, slot, four, same⟩)
  | listens read state => exact .listens ((place_iff rel reads read).1.mpr state)
  | refused one read refusal error =>
    rcases refusal_cause refusal error with ⟨rfl, port | address⟩ | ⟨rfl, group⟩ | ⟨rfl, four⟩
    · refine .port ?_
      change UInt16.ofNat rp.val = 0
      rw [show rp = 0#u16 from port]
      rfl
    · exact .address ⟨_, net_ one, address⟩
    · exact .group ⟨_, net_ one, group⟩
    · exact .connected ((place_iff rel reads read).2.mpr four)
  | busy read no => exact .room (by rw [seen read]; exact (noRoom_iff rel read taken).mpr no)
  | reset one queued => exact .reply (pair one ▸ (replyWaits_iff rel _).mpr queued)
  | @named net row g one read closed refusal can free quiet =>
    refine ⟨rfl, fun why cause => ?_⟩
    obtain ⟨-, port, valid⟩ := TcpLayerTopHandshakeTrace.open_active_refusal_none_facts row ⟨net, lp, rp⟩
      (by rw [TcpEffect.open_active_refusal_eq, refusal])
    rw [Network.remoteInvalid, Bool.or_eq_false_iff] at valid
    cases cause with
    | port none_ => exact port ((TcpLayerDispatch.u16_ofNat_inj rp 0#u16).mp none_)
    | address none_ =>
      obtain ⟨_, same, none_⟩ := none_
      obtain rfl := Option.some.inj ((net_ one).symm.trans same)
      rw [valid.2] at none_; cases none_
    | versions mixed => rw [net_ one] at mixed; cases mixed
    | group group =>
      obtain ⟨_, same, group⟩ := group
      obtain rfl := Option.some.inj ((net_ one).symm.trans same)
      rw [valid.1] at group; cases group
    | connected here => have four := (place_iff rel reads read).2.mp here; rw [closed] at four; exact four
    | taken there =>
      rw [← pair one] at there
      obtain ⟨i, other, slot, four, same⟩ := (held_iff rel reads _).mp there
      refine free ⟨i, other, fun here => ?_, slot, four, same⟩
      obtain ⟨_, _, _, found⟩ := slot
      rw [here] at found
      rw [Option.some.inj (Library.ok_inj (found.symm.trans read)), closed] at four
      exact four
    | room no => rw [seen read] at no; exact (noRoom_iff rel read taken).mp no can
    | listens here => have state := (place_iff rel reads read).1.mp here; rw [closed] at state; cases state
    | reply waits => exact quiet ((replyWaits_iff rel _).mp (pair one ▸ waits))

end Answers

/-- The answer of an OPEN in a state of the host's relation, under every reading of its log. -/
theorem open_answers {c : TcpInit M Bf Rn Rw Ow} {now : U64} {call : TcpHostCall} {octets : Slice U8}
    {answer : TcpHostAnswer} {read : List U8} {ring : Slice Owed} {filled : Usize → Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (present : ∀ slot, ∃ found,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok found ∧
        filled slot = found.isSome)
    (taken : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring)
    (opens : opensCall call = true)
    (run : inPlaceCall mem s now (call, octets) = ok ((answer, read), s')) :
    AnswerOk mem c l cs filled ring.val.length now (call, octets) answer := by
  have asked := in_place_call run
  have clock := rel.clock_inv
  obtain ⟨_, _, rows, -⟩ := rel.witness
  obtain ⟨_, count, -⟩ := rows.count_ok
  cases call with
  | OpenActive slot la lp ra rp =>
    dsimp only at asked
    rw [stepped_eq] at asked
    have carries net := TcpLayerCookieAdvertised.deviceMss_pos net s.device_mtu
      (by rw [clock.device_mtu_eq]; exact clock.device_mtu_range)
    exact active_answer rel reads (present slot) taken (.of_clock (clock := effNow s now)
      (open_active_says (s := { s with clock := effNow s now }) laws count clock.owed_start_lt
        clock.owed_cap_ok clock.owed_len_le carries asked))
  | OpenPassive slot port bound =>
    dsimp only at asked
    rw [stepped_eq] at asked
    exact passive_answer rel reads (present slot) taken
      (.of_clock (clock := effNow s now) (open_passive_says (s := { s with clock := effNow s now }) laws
        clock.owed_start_lt clock.owed_cap_ok asked))
  | _ => cases opens

end TcpLayerAcceptance
