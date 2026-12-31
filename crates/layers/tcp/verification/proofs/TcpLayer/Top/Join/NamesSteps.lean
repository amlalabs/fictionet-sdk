import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Top.Join.NamesKept
import TcpLayer.Top.Join.ResolutionHost

/-! # The host's steps keep the rule on a refused RECEIVE

`NamesOk.of_quiet`: a step with no call of the program in it that keeps the rows.
`NamesOk.of_call`: a host call, from what it does to the rows (`CallRows`). Only a RECEIVE
owes a fact of its own: the host refuses it by itself only when no row holds the name. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {settled : Nat → Nat → Prop} {before after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
  {h xs : List LayerEv} {receiveBytes : Nat → Usize} {deviceMtu : U32} {key : Std.Array U8 32#usize}
  {cookies : Option Cookie.Tag}

theorem unnamed_of_above (above : es.flatMap CallsEv.above = tookAbove tcpReading h xs)
    (none_ : ∀ a ∈ tookAbove tcpReading h xs, asksOpen a = false) (nm : Nat) : ¬ NameGiven es nm := by
  intro named
  obtain ⟨a, member, is⟩ := asked_of_nameGiven named
  rw [none_ a (above ▸ member)] at is
  cases is

/-- An event of a step that gives a record up is the ABORT or the RELEASE the program made on its name,
and that was taken. -/
theorem called_of_logged (logged : OnlyLogged (toHostLog (l ++ es))) {nm : Nat} {x : Tagged Msg}
    (member : x ∈ subLog nm (toHostLog es)) {e : Entry Msg} (is : x.ev = .entry e) (gives : Entry.discards e = true) :
    Up.user nm .taken ∈ es.flatMap CallsEv.up ∧ ∃ t c, e = .user t c ∧ (c = .abort ∨ c = .release) ∧
      (Above.call nm c.toAsk ∈ es.flatMap CallsEv.above ∨
        ∃ o, Above.opens o c.toAsk ∈ es.flatMap CallsEv.above) :=
  called_of_discards member is gives fun t same => logged.nothing_reclaimed nm x t
    (by rw [toHostLog_append]; exact List.mem_append_right _ (Uniq.mem_subLog member)) (same ▸ is)

/-- A step gives up only a name that the program aborted or released, and that was taken. -/
theorem noneGiveUp_of_above (logged : OnlyLogged (toHostLog (l ++ es))) {nm : Nat}
    (unasked : Up.user nm .taken ∈ es.flatMap CallsEv.up → ∀ ask, ask = UserAsk.abort ∨ ask = .release →
      Above.call nm ask ∉ es.flatMap CallsEv.above ∧ ∀ o, Above.opens o ask ∉ es.flatMap CallsEv.above) :
    NoneGiveUp es nm := by
  intro x member e is
  by_contra gives
  obtain ⟨taken, _, c, -, which, asked⟩ := called_of_logged logged member is (Bool.eq_true_of_not_eq_false gives)
  obtain ⟨uncalled, unopened⟩ := unasked taken c.toAsk (by rcases which with rfl | rfl <;> simp [UserCall.toAsk])
  exact asked.elim uncalled fun ⟨o, asks⟩ => unopened o asks

/-- A step releases only a name on which the program made a RELEASE. -/
theorem unreleased_of_above (logged : OnlyLogged (toHostLog (l ++ es))) {nm : Nat}
    (unasked : Above.call nm .release ∉ es.flatMap CallsEv.above ∧
      ∀ o, Above.opens o .release ∉ es.flatMap CallsEv.above) : ¬ NameReleased es nm := by
  rintro ⟨x, member, t, is⟩
  obtain ⟨-, _, c, same, -, asked⟩ := called_of_logged logged member is rfl
  cases same
  exact asked.elim unasked.1 fun ⟨o, asks⟩ => unasked.2 o asks

/-- A step with no call of the program in it. An upper refusal, which reads as an ABORT on
the name 0, is none. -/
theorem NamesOk.of_quiet (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (k : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading l h)
    (k' : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading (l ++ es) (h ++ xs))
    (logged : OnlyLogged (toHostLog (l ++ es)))
    (none_ : ∀ a ∈ tookAbove tcpReading h xs, a = .call 0 .abort)
    (rows : HoldersKept mem before after) (opened : Opened (l ++ es)) :
    NamesOk mem settled after (l ++ es) := by
  have above : es.flatMap CallsEv.above = tookAbove tcpReading h xs := (k.step k').2.1
  refine ok.of_holders lasting (receiveQuiet_of_above fun nm asked => ?_)
    (unnamed_of_above above fun a member => by rw [none_ a member]; rfl)
    (fun nm named => noneGiveUp_of_above logged fun _ ask _ => ⟨fun asked => ?_, fun o asked => ?_⟩)
    (fun nm => unreleased_of_above logged ⟨fun asked => ?_, fun o asked => ?_⟩) rows opened
  · have is := none_ _ (above ▸ asked)
    cases is
  · have is := none_ _ (above ▸ asked)
    injection is with zero _
    exact named zero
  all_goals
    have is := none_ _ (above ▸ asked)
    cases is

/-- The rule on the events a call adds: only a RECEIVE can break it. -/
private theorem refused_of_call (ok : NamesOk mem settled before l)
    (wide : HostReceiveRefusedOk (l ++ es) fun _ _ => True)
    (given : ∀ t nm why, CallsEv.hostRefused t (.call nm .receive) why ∈ es →
      es = [.hostRefused t (.call nm .receive) why] ∧
        (RowHolds mem before nm → nm ∉ HostForm.names (toHostLog l))) :
    HostReceiveRefusedOk (l ++ es) settled := by
  intro i t nm why found
  refine ⟨(wide i t nm why found).1, ?_⟩
  by_cases old : i < l.length
  · rw [List.getElem?_append_left old] at found
    rw [List.take_append_of_le_length (Nat.le_of_lt old)]
    exact (ok.refused i t nm why found).2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at found
    obtain ⟨alone, free⟩ := given t nm why (List.mem_of_getElem? found)
    obtain rfl : k = 0 := by
      have small := (List.getElem?_eq_some_iff.mp found).1
      rw [alone, List.length_singleton] at small
      omega
    rw [Nat.add_zero, List.take_left]
    exact ok.refuse free

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {cookieKey : Option TcpCookieKey}

private theorem asked_call {q : HostQ} {x : HostA} (a : Above)
    (member : a ∈ tookAbove tcpReading h [.above (.call q), .up (.answer x)]) :
    a = tcpReading.above (ups h) (.call q) := by
  simpa [tookAbove] using member

private theorem setting_plain (setting : fictionet_interface_streams.tcp.TcpSetting) (nm : Nat) :
    asksOpen (.call nm (tcpSettingAsk setting)) = false ∧ tcpSettingAsk setting ≠ .receive ∧
      tcpSettingAsk setting ≠ .abort ∧ tcpSettingAsk setting ≠ .release := by
  cases setting with
  | HopLimit limit =>
    cases limit with
    | Default => exact ⟨rfl, nofun, nofun, nofun⟩
    | Set v => unfold tcpSettingAsk; dsimp only; split <;> exact ⟨rfl, nofun, nofun, nofun⟩
  | KeepAliveMs ms => unfold tcpSettingAsk; dsimp only; split <;> exact ⟨rfl, nofun, nofun, nofun⟩
  | _ => exact ⟨rfl, nofun, nofun, nofun⟩

/-- What reads as an OPEN is one. -/
theorem opens_of_ask {q : HostQ} (opens : asksOpen (tcpReading.above (ups h) (.call q)) = true) :
    opensCall q.1 = true := by
  obtain ⟨c, data⟩ := q
  cases c with
  | Set nm setting => exact absurd ((setting_plain setting (tcpNameId nm)).1.symm.trans opens) (by decide)
  | OpenActive | OpenPassive => rfl
  | _ => cases opens

theorem toAsk_ne_of_setting {c : UserCall} (setting : c.isSetting = true) : c.toAsk ≠ .abort := by
  cases c <;> first | (cases setting; done) | exact fun h => by cases h

/-- A step with no call of the program in it takes no setting. -/
theorem Opened.of_quiet (opened : Opened l)
    (k : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) (h ++ xs))
    (none_ : ∀ a ∈ tookAbove tcpReading h xs, a = .call 0 .abort) {t : Nat}
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es) :
    Opened (l ++ es) := by
  have above : es.flatMap CallsEv.above = tookAbove tcpReading h xs := (k.step rel'.kept).2.1
  refine opened.step rel' timed fun nm x member y is setting => ?_
  obtain ⟨_, _, c, -, set, asked⟩ := setting_of_mem member is setting
  rw [above] at asked
  rcases asked with asked | ⟨o, asked⟩
  · injection none_ _ asked with _ same
    exact (toAsk_ne_of_setting set same).elim
  · cases none_ _ asked

/-- A SET that the host takes is on a live row of the named generation. -/
private theorem live_of_set {now : U64} {who : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = .ok n)
    (run : Tcp.host_set mem before now who setting = .ok (x, after)) (taken : x = .Taken) :
    ∃ row, SlotSome mem before who.row row ∧ row.incarnation.state ≠ .Closed ∧ row.generation = who.generation := by
  have opens := run
  rw [TcpEffect.Tcp.host_set_eq] at opens
  obtain ⟨⟨o, back⟩, select, opens⟩ := Library.bind_ok_inv opens
  simp only [uncurry_apply_pair] at opens
  cases o with
  | none =>
    obtain ⟨answered, -⟩ := Library.ok_pair_inj opens
    rw [taken] at answered; cases answered
  | some row =>
    by_cases stale : ¬ TcpEffect.ownsName row who.generation ∨ row.incarnation.state = .Closed
    · rw [TcpLayerHostSet.host_set_refused mem before now who setting select stale] at run
      obtain ⟨answered, -⟩ := Library.ok_pair_inj run
      rw [taken] at answered; cases answered
    · simp only [not_or, not_not] at stale
      obtain ⟨entry, _, read, again⟩ := laws.rows.1 before.rows who.row
      obtain rfl : entry = some row := congrArg Prod.fst (Library.ok_inj (again.symm.trans select))
      exact ⟨row, slotSome_of_read laws counted read, stale.2, stale.1.1⟩

theorem Opened.of_call (opened : Opened l)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before l h) {q : HostQ} {x : HostA} {now : U64}
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es)
      (h ++ [.above (.call q), .up (.answer x)]))
    (run : inPlaceCall mem before now q = .ok (x, after)) {t : Nat}
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es) :
    Opened (l ++ es) := by
  obtain ⟨-, above, up, -⟩ := rel.kept.step rel'.kept
  change es.flatMap CallsEv.above = _ at above
  change List.Forall₂ tcpReading.up [.answer x] (es.flatMap CallsEv.up) at up
  refine opened.step rel' timed fun nm e member y is setting => ?_
  obtain ⟨told, _, c, -, set, asked⟩ := setting_of_mem member is setting
  rw [above] at asked
  obtain ⟨d, data⟩ := q
  obtain ⟨who, value, rfl, rfl⟩ : ∃ who value, d = .Set who value ∧ nm = tcpNameId who := by
    rcases asked with asked | ⟨o, asked⟩ <;> have asks := asked_call _ asked
    · cases d with
      | Set who value => injection asks with same _; exact ⟨who, value, rfl, same⟩
      | _ => cases c <;> first | (cases set; done) | cases asks
    · cases d <;> cases c <;> first | (cases set; done) | cases asks
  have taken : x.1 = .Taken := by
    obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
    obtain rfl := List.forall₂_nil_left_iff.mp rest
    rw [same] at told
    obtain rfl := List.mem_singleton.mp told
    obtain ⟨answer, out⟩ := x
    cases answer with
    | Taken => rfl
    | Named _ => cases reads
    | Received _ | Status _ => obtain ⟨_, same⟩ := reads; cases same
    | Refused _ => rcases reads with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> cases same
  unfold inPlaceCall at run
  dsimp only at run
  obtain ⟨⟨answer, s2⟩, hostRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  rw [TcpEffect.Tcp.host_call_eq] at hostRun
  obtain ⟨⟨now1, s1⟩, clock, hostRun⟩ := Library.bind_ok_inv hostRun
  simp only [uncurry_apply_pair] at hostRun
  obtain ⟨cs, _, rows, _⟩ := rel.witness
  have sameRows := (step_clock_rows clock).1
  obtain ⟨row, slot, live, generation⟩ := live_of_set laws
    (by rw [sameRows]; exact rows.count_ok.imp fun _ found => found.1) hostRun taken
  unfold SlotSome at slot
  rw [sameRows] at slot
  obtain ⟨inc, _, matched, _⟩ : LastIncMatched deviceMtu laws (cs (slotRecordId who.row row)).getLast? l
      (slotRecordId who.row row) row := by
    by_cases four : HasFourTuple row.state
    · exact ((rows.slot_wf who.row row slot).connected four).matched
    · exact ((rows.slot_wf who.row row slot).listener (by
        cases state : row.state <;> simp_all [HasFourTuple])).2
  have := matched.in_names
  unfold slotRecordId at this
  rwa [generation] at this

/-- The invariant on the FIN where a CLOSE is refused. -/
private theorem sendSide_of_rel (rel : TcpTopRel mem laws config key cookieKey deviceMtu before l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem before i row) : TcpEffect.SendSide row := by
  obtain ⟨_, _, rows, _⟩ := rel.witness
  refine ⟨fun listening => ((rows.pre_sync_clean i row slot).2.1 listening).1, fun after => ?_⟩
  have four : HasFourTuple row.state := by
    change HasFourTuple row.incarnation.state
    rcases after with state | state | state | state | state <;> rw [state] <;> trivial
  obtain ⟨_, _, matched, _⟩ := ((rows.slot_wf i row slot).connected four).matched
  exact matched.fin_in_closing after

theorem NamesOk.of_call (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before l h) {q : HostQ} {x : HostA}
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es)
      (h ++ [.above (.call q), .up (.answer x)]))
    (rows : CallRows mem before after q.1 x.1)
    (receive : ∀ nm count, q.1 = .ReceiveRead nm count → ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows nm.row = .ok (some row) →
      TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ HostForm.names (toHostLog l))
    (opened : Opened (l ++ es)) : NamesOk mem settled after (l ++ es) := by
  obtain ⟨-, above, up, -⟩ := rel.kept.step rel'.kept
  change es.flatMap CallsEv.above = _ at above
  change List.Forall₂ tcpReading.up [.answer x] (es.flatMap CallsEv.up) at up
  -- Only an OPEN gives a name, the one it answers with.
  have gives : ∀ nm, NameGiven es nm → opensCall q.1 = true ∧ ∃ who, x.1 = .Named who ∧ nm = tcpNameId who := by
    intro nm named
    obtain ⟨a, member, is⟩ := asked_of_nameGiven named
    rw [above] at member
    rw [asked_call a member] at is
    obtain ⟨who, out, answered, same⟩ := answered_of_nameGiven (xs := [.up (.answer x)]) up named
    obtain rfl := Told.answer.inj (List.mem_singleton.mp answered)
    exact ⟨opens_of_ask is, who, rfl, same⟩
  have unnamed (refused : opensCall q.1 = true → ∀ who, x.1 ≠ .Named who) (nm : Nat) : ¬ NameGiven es nm := fun given =>
    let ⟨opens, who, answered, _⟩ := gives nm given
    refused opens who answered
  -- Only an ABORT or a RELEASE that is taken gives a name up, the one it is on.
  have gaveUp : ∀ nm (y : Tagged Msg) e, y ∈ subLog nm (toHostLog es) → y.ev = .entry e → Entry.discards e = true →
      x.1 = .Taken ∧ ∃ who t, nm = tcpNameId who ∧
        ((q.1 = .Abort who ∧ e = .user t .abort) ∨ (q.1 = .Release who ∧ e = .user t .release)) := by
    intro nm y e member is gives
    obtain ⟨told, t, c', rfl, which, asked | ⟨o, asked⟩⟩ := called_of_logged rel'.only_logged member is gives <;>
      rw [above] at asked <;> have asks := asked_call _ asked
    · have taken : x.1 = .Taken := by
        obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
        obtain rfl := List.forall₂_nil_left_iff.mp rest
        rw [same] at told
        obtain rfl := List.mem_singleton.mp told
        obtain ⟨answer, out⟩ := x
        cases answer with
        | Taken => rfl
        | Named _ => cases reads
        | Received _ | Status _ => obtain ⟨_, same⟩ := reads; cases same
        | Refused _ => rcases reads with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> cases same
      obtain ⟨c, data⟩ := q
      cases c with
      | Abort who =>
        injection asks with same asks
        exact ⟨taken, who, t, same, .inl ⟨rfl, by rcases which with rfl | rfl <;> first | rfl | cases asks⟩⟩
      | Release who =>
        injection asks with same asks
        exact ⟨taken, who, t, same, .inr ⟨rfl, by rcases which with rfl | rfl <;> first | rfl | cases asks⟩⟩
      | Set who setting =>
        injection asks with _ same
        obtain ⟨-, -, noAbort, noRelease⟩ := setting_plain setting 0
        rcases which with rfl | rfl
        · exact (noAbort same.symm).elim
        · exact (noRelease same.symm).elim
      | _ => rcases which with rfl | rfl <;> cases asks
    · obtain ⟨c, data⟩ := q
      cases c <;> rcases which with rfl | rfl <;> cases asks
  have none_ : ∀ nm, (∀ who, givesUpCall q.1 = some who → x.1 = .Taken → nm ≠ tcpNameId who) →
      NoneGiveUp es nm := by
    intro nm free y member e is
    by_contra gives
    obtain ⟨taken, who, _, same, ⟨call, -⟩ | ⟨call, -⟩⟩ :=
      gaveUp nm y e member is (Bool.eq_true_of_not_eq_false gives) <;>
      exact free who (by rw [call]; rfl) taken same
  have unreleased : ∀ nm, (∀ who, q.1 = .Release who → x.1 = .Taken → nm ≠ tcpNameId who) →
      ¬ NameReleased es nm := by
    rintro nm free ⟨y, member, _, is⟩
    obtain ⟨taken, who, _, same, ⟨-, other⟩ | ⟨call, -⟩⟩ := gaveUp nm y _ member is rfl
    · cases other
    · exact free who call taken same
  have counted : Counted (l ++ es) := by
    refine ok.counted.step opened (fun nm numbered new => none_ nm ?_) fun nm given => ?_
    · rintro who gives taken rfl
      obtain ⟨old, prior, named⟩ := rows.gave_up gives taken
      rw [tcpNameId_mod, ← named] at numbered
      refine new (?_ : tcpNameId ⟨who.row, who.generation⟩ ∈ _)
      exact named ▸ ok.named prior fun zero => numbered (congrArg UScalar.val zero)
    · obtain ⟨opens, who, answered, rfl⟩ := gives nm given
      rw [answered] at rows
      rw [tcpNameId_mod, rows.next opens]
      exact Nat.succ_le_succ (ok.counted.generation_le rel)
  have refused : HostReceiveRefusedOk (l ++ es) settled := by
    refine refused_of_call ok rel'.kept.allowed.2.2.2.2.2.2.2.1 fun t nm why member => ?_
    have asks : Above.call nm .receive = tcpReading.above (ups h) (.call q) :=
      asked_call _ (above ▸ List.mem_flatMap.mpr ⟨_, member, List.mem_singleton.mpr rfl⟩)
    obtain ⟨c, data⟩ := q
    cases c with
    | ReceiveRead who count =>
      injection asks with same
      subst same
      obtain ⟨alone, free⟩ := receive who count rfl _ member rfl
      refine ⟨alone, fun ⟨i, row, ⟨_, _, _, read⟩, named, owned⟩ => ?_⟩
      have same := tcpNameId_inj named
      obtain ⟨rfl, generation⟩ : i = who.row ∧ row.generation = who.generation :=
        ⟨congrArg (·.row) same, congrArg (·.generation) same⟩
      exact free row read ⟨generation, owned⟩
    | Set who setting =>
      injection asks with _ same
      exact ((setting_plain setting 0).2.1 same.symm).elim
    | _ => cases asks
  have given_of_old : ∀ {i : Usize} {row old : conn.Conn Bf Rn}, SlotSome mem before i old →
      row.generation = old.generation → row.generation ≠ 0#u64 → NameGiven (l ++ es) (slotRecordId i row) := by
    intro i row old prior same given
    have id_eq : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
    rw [id_eq]
    exact nameGiven_append.mpr (.inl (ok.numbered i old prior (same ▸ given)))
  cases rows with
  | kept rows quiet over =>
    refine ⟨refused, fun nm => ?_, fun i row slot given => ?_, opened, counted, fun i row slot gone => by
      obtain ⟨old, prior, same⟩ := rows.holders.back i row slot
      exact same.shut (ok.released i old prior (same.orphaned.symm.trans gone)), fun i row slot => by
      obtain ⟨old, prior, same⟩ := rows.holders.back i row slot
      exact (ok.rows i old prior).of_same same.generation same.orphaned same.closed same.drained
        (fun later _ => unnamed quiet later)
        (unreleased _ fun who release taken _ =>
          nomatch release.symm.trans (over who (by rw [release]; rfl) taken).1)
        fun _ live => none_ _ fun who gives taken is => live (by
          obtain rfl : i = who.row := congrArg (·.row) (tcpNameId_inj is)
          exact (over who gives taken).2.2 row slot)⟩
    rotate_left
    · obtain ⟨old, prior, same⟩ := rows.holders.back i row slot
      exact given_of_old prior same.generation given
    rcases ok.names nm with gone | gone | holds
    · exact .inl (nameGone_append gone (unnamed quiet nm))
    · exact .inr (.inl (lasting _ _ _ (by simp) gone))
    · exact .inr (.inr (holds.of_kept rows.holders))
  | @opened at_ next row answered later others slot holder _ =>
    let fresh : Nat := tcpNameId { row := at_, generation := next }
    have newGiven : NameGiven es fresh := by
      obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
      obtain ⟨_, _⟩ := x
      obtain rfl : _ = _ := answered
      exact nameGiven_of_named (by rw [same, show u = .named fresh from reads]; exact List.mem_cons_self ..)
    have single : ∀ nm, NameGiven es nm → nm = fresh := by
      intro nm named
      obtain ⟨-, who, is, rfl⟩ := gives nm named
      cases is.symm.trans answered
      rfl
    have generation : row.generation = next := UScalar.eq_of_val_eq (congrArg (·.1) holder)
    refine ⟨refused, fun nm => ?_, fun i found there given => ?_, opened, counted, fun i found there gone => ?_,
      fun i found there => ?_⟩
    rotate_left 3
    · by_cases here : i = at_
      · subst here
        obtain rfl := SlotSome.unique there slot
        obtain ⟨_, _, inv, _⟩ := rel.witness
        refine .of_opened (fun g member => (inv.gen_mono i g member).2) (generation ▸ later.ge) (fun nm named => ?_)
          (congrArg (·.2.2) holder) (none_ _ fun _ _ taken => nomatch answered.symm.trans taken)
        rw [single nm named]; unfold slotRecordId; rw [generation]
      · obtain ⟨old, prior, same⟩ := others.back i found here there
        refine (ok.rows i old prior).of_same same.generation same.orphaned same.closed same.drained
          (fun nm place named => here ?_)
          (unreleased _ fun _ _ taken => nomatch answered.symm.trans taken)
          fun _ _ => none_ _ fun _ _ taken => nomatch answered.symm.trans taken
        rw [single nm named] at place
        exact UScalar.eq_of_val_eq (place.symm.trans (tcpNameId_row _))
    rotate_left 2
    · by_cases here : i = at_
      · subst here
        obtain rfl := SlotSome.unique there slot
        exact nomatch gone.symm.trans (congrArg (·.2.2) holder)
      · obtain ⟨old, prior, same⟩ := others.back i found here there
        exact same.shut (ok.released i old prior (same.orphaned.symm.trans gone))
    rotate_left
    · by_cases here : i = at_
      · subst here
        obtain rfl := SlotSome.unique there slot
        unfold slotRecordId
        rw [generation]
        exact nameGiven_append.mpr (.inr newGiven)
      · obtain ⟨old, prior, same⟩ := others.back i found here there
        exact given_of_old prior same.generation given
    by_cases is : nm = fresh
    · refine .inr (.inr ⟨at_, row, slot, ?_, congrArg (·.2.2) holder⟩)
      rw [is]; unfold slotRecordId; rw [generation]
    · have quiet : ¬ NameGiven es nm := fun named => is (single nm named)
      rcases ok.names nm with gone | gone | ⟨i, old, prior, named, owned⟩
      · exact .inl (nameGone_append gone quiet)
      · exact .inr (.inl (lasting _ _ _ (by simp) gone))
      · by_cases here : i = at_
        · refine .inl fun given => .inr ⟨fresh, nameGiven_append.mpr (.inr newGiven), ?_, ?_⟩
          · rw [← named, slotRecordId_row, here]; exact tcpNameId_row _
          · obtain ⟨_, _, inv, _⟩ := rel.witness
            have below := inv.gen_mono i old.generation (by
              have member := mem_names_of_nameGiven ((nameGiven_append.mp given).resolve_right quiet)
              rw [← named] at member; exact member)
            rw [← named, here]
            show at_.val * 2 ^ 64 + old.generation.val < at_.val * 2 ^ 64 + next.val
            omega
        · obtain ⟨row', late, same⟩ := others.forth i old here prior
          exact .inr (.inr ⟨i, row', late, (same.id_eq i).trans named, same.orphaned.trans owned⟩)
  | @released who old row asked answered others prior named slot holder shut =>
    have quiet : ∀ nm, ¬ NameGiven es nm := unnamed fun opens => by rw [asked] at opens; cases opens
    have logged : ∃ x ∈ subLog (tcpNameId who) (toHostLog es), ∃ t, x.ev = .entry (.user t .release) := by
      obtain ⟨c, data⟩ := q
      obtain rfl : c = .Release who := asked
      refine released_of_above (by rw [above]; exact List.mem_cons_self ..) ?_
      intro n why refusal
      obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
      obtain rfl := List.forall₂_nil_left_iff.mp rest
      rw [same] at refusal
      obtain ⟨answer, out⟩ := x
      obtain rfl : answer = .Taken := answered
      obtain ⟨m, taken⟩ := reads
      rw [taken] at refusal
      cases List.mem_singleton.mp refusal
    refine ⟨refused, fun nm => ?_, fun i found there given => ?_, opened, counted, fun i found there gone => ?_,
      fun i found there => ?_⟩
    rotate_left 3
    · by_cases here : i = who.row
      · subst here
        obtain rfl := SlotSome.unique there slot
        refine (ok.rows _ old prior).of_released (UScalar.eq_of_val_eq holder.2.generation) (fun nm _ => quiet nm)
          holder.1 ?_
        have is : slotRecordId who.row old = tcpNameId who := by unfold slotRecordId; rw [named]
        exact is ▸ logged
      · obtain ⟨old, earlier, same⟩ := others.back i found here there
        have elsewhere : ∀ who', q.1 = .Release who' → slotRecordId i old ≠ tcpNameId who' := by
          rintro who' call is
          cases asked.symm.trans call
          exact here (congrArg (·.row) (tcpNameId_inj is))
        refine (ok.rows i old earlier).of_same same.generation same.orphaned same.closed same.drained
          (fun nm _ => quiet nm)
          (unreleased _ fun who' call _ => elsewhere who' call) fun _ _ => none_ _ fun who' gives _ => by
            rw [asked] at gives
            exact elsewhere who' (by rw [asked, Option.some.inj gives])
    rotate_left 2
    · by_cases here : i = who.row
      · subst here
        obtain rfl := SlotSome.unique there slot
        exact shut (sendSide_of_rel rel prior) (ok.released _ old prior)
      · obtain ⟨old, earlier, same⟩ := others.back i found here there
        exact same.shut (ok.released i old earlier (same.orphaned.symm.trans gone))
    rotate_left
    · by_cases here : i = who.row
      · subst here
        obtain rfl := SlotSome.unique there slot
        exact given_of_old prior (UScalar.eq_of_val_eq holder.2.generation) given
      · obtain ⟨old, earlier, same⟩ := others.back i found here there
        exact given_of_old earlier same.generation given
    rcases ok.names nm with gone | gone | ⟨i, held, heldSlot, name_, owned⟩
    · exact .inl (nameGone_append gone (quiet nm))
    · exact .inr (.inl (lasting _ _ _ (by simp) gone))
    · by_cases here : i = who.row
      · refine .inl fun _ => .inl ?_
        obtain rfl : held = old := SlotSome.unique (here ▸ heldSlot) prior
        have is : nm = tcpNameId who := by
          rw [← name_, here]; unfold slotRecordId; rw [named]
        obtain ⟨x, member, t, gives⟩ := logged
        exact recordGivenUp_of_mem (is ▸ member) ⟨_, gives, rfl⟩ (quiet nm)
      · obtain ⟨row', late, same⟩ := others.forth i held here heldSlot
        exact .inr (.inr ⟨i, row', late, (same.id_eq i).trans name_, same.orphaned.trans owned⟩)

#print axioms NamesOk.of_quiet
#print axioms NamesOk.of_call
#print axioms Opened.of_call
#print axioms Opened.of_quiet

end TcpLayerTopJoin
