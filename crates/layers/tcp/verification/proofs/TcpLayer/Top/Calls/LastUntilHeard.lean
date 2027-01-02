import RfcFormTcpUniqAnswers
import TcpLayer.Lemmas.Late.HalfOpenStays
import TcpLayer.Lemmas.Late.NoSynTimeout
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Top.Calls.Closes
import TcpLayer.Top.Calls.HeardOnRecord

/-! # A connection that is being opened is the record's last one until another segment comes

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`, where `tl₂` is one call that takes one segment at most. The last
connection of `xs` took a SYN. The last one of `ys` took one too, and it is the same (`still_open`). Else the first went back to
LISTEN in the call. A segment would have done that, or a hard ICMP error, and then none is left for the new connection. Or R2 of
its SYN did, and then its wait began before that of the new one. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives (cut next_start later_not_fresh begun_not_fresh)
open TcpLayerTopInv TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {tl tl₁ tl₂ : List (Tagged Msg)} {xs ys zs : List (Inc Msg)}
  {s s₁ s₂ : Inc Msg → Nat → List (Option Bool)} {h h₁ h₂ : Inc Msg → Bool} {now : Nat}

/-- Once a SYN of ours has gone, our initial number is chosen. -/
private theorem unsent_of_iss {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (none_ : (sndState a p).iss = none) {x : Tx} (sent : .sent x ∈ p) :
    x.seg.header.flags.syn = false := by
  induction p using List.reverseRecOn with
  | nil => cases sent
  | append_singleton p e ih =>
    have before := SendStream.iss_none_before none_
    rcases List.mem_append.mp sent with old | new
    · exact ih (fun pe there => events pe (SendStream.withPrefix_append_mem there)) before old
    · cases List.mem_singleton.mp new
      by_contra syn
      have syn := Bool.not_eq_false _ ▸ syn
      have rst := SendStream.syn_no_rst (events _ (mem_withPrefix_split p _ [])).sent_rules syn
      rw [sndState_snoc] at none_
      simp [sndStep, rst, keepAliveForm, before, Segment.isSyn, syn] at none_

/-- Until our SYN has gone, the layer below puts nothing off but a SYN. -/
theorem no_text_put_off (r : CodeRead cfgOf secret tolPpm tl zs s h) {k : Nat} {z : Inc Msg} (atZ : zs[k]? = some z)
    {u : List (Entry Msg)} (early : u <+: entries z.log) (none_ : (sndState z.agreed (proj u)).iss = none)
    (t : Nat) (seq : UInt32) :
    .lowerDeferred t seq false ∉ u := fun put => by
  obtain ⟨_, _, _, trace⟩ := r.reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem put
  obtain ⟨rest, whole⟩ := early
  obtain ⟨a, v, b, split, rfl, of_⟩ := entries_split (e := .lowerDeferred t seq false) (pre := u₁) (post := u₂ ++ rest)
    (by rw [← whole]; simp)
  obtain rfl : v = .entry (.lowerDeferred t seq false) := by
    cases v with
    | entry => rw [List.mem_singleton.mp of_]
    | rebuilt =>
      cases List.mem_singleton.mp of_
      obtain ⟨_, _, no⟩ | ⟨_, _, no⟩ := rebuilt_segment_of_reads r.reads atZ (e := .lowerDeferred t seq false)
        (by rw [split]; simp) <;> cases no
    | _ => simp [entries] at of_
  obtain ⟨front, rfl, own⟩ : ∃ front, a = z.carried ++ front ∧ z.own = front ++ .entry (.lowerDeferred t seq false) :: b := by
    rcases List.append_eq_append_iff.mp (show z.carried ++ z.own = a ++ _ :: b from split) with ⟨m, rfl, own⟩ | ⟨m, more, own⟩
    · exact ⟨m, rfl, own⟩
    cases m with
    | nil => exact ⟨[], by simpa using more.symm, own.symm⟩
    | cons w m =>
      obtain ⟨rfl, -⟩ := List.cons.inj own
      cases carried_no_timer r.reads r.cleanListen r.openFirst r.passiveFirst r.noPassiveIcmp r.timer _ _ atZ
        (.entry (.lowerDeferred t seq false)) (by rw [more]; simp)
  obtain ⟨x, sent, syn⟩ := syn_before_text r.reads r.cleanListen r.text atZ own rfl
  refine nomatch syn.symm.trans (unsent_of_iss (fun pe there => trace.events_ok pe ?_) none_ (x := x) ?_)
  · rw [← whole, SendStream.proj_append]; exact SendStream.withPrefix_append_mem there
  · rw [entries_append, List.append_assoc, SendStream.proj_append, SendStream.proj_append]
    exact List.mem_append_right _ (List.mem_append_left _ sent)

private theorem received_of_rxs {p : List Event} {rx : Rx} (inside : rx ∈ rxs p) : .received rx ∈ p := by
  obtain ⟨e, there, is⟩ := List.mem_filterMap.mp inside
  cases e <;> cases is
  exact there

/-- A protocol event of a log is one of its events. -/
private theorem event_of_proj {l : List (Ev Msg)} (shape : ShapeOk (entries l)) {w : Event} (inside : w ∈ proj (entries l)) :
    ∃ e, (.entry e ∈ l ∨ .rebuilt e ∈ l) ∧ match w with
      | .received rx => ∃ more, e = .received rx more
      | .sent tx => ∃ more, e = .sent tx more
      | .closed t cause => e = .wire (.closed t cause)
      | _ => True := by
  obtain ⟨e, there, shows⟩ := List.mem_filterMap.mp inside
  have shape := shape e there
  obtain ⟨v, there, of_⟩ := TcpLayerReceiveGives.mem_entries.mp there
  refine ⟨e, ?_, ?_⟩
  · cases v with
    | entry => exact .inl (List.mem_singleton.mp of_ ▸ there)
    | rebuilt => exact .inr (List.mem_singleton.mp of_ ▸ there)
    | dropped => cases of_
    | reset => cases List.mem_singleton.mp of_; cases shows
  · cases e with
    | user _ call => cases call <;> cases shows; trivial
    | wire w => cases shows; cases w <;> first | exact shape.elim | trivial
    | sent | received => cases shows; exact ⟨_, rfl⟩
    | _ => cases shows

/-- Each segment of ours is the answer to a segment that came, or that of an ABORT. -/
def ResetsWait (record : List (Ev Msg)) : Prop := ∀ a tx more b, record = a ++ .entry (.sent tx more) :: b →
  ∃ front e, a = front ++ [.entry e] ∧ (∀ tx more, e ≠ .sent tx more) ∧
    ((∃ r m, e = .received r m) ∨ ∃ t rest, b = .entry (.wire (.closed t .abort)) :: rest)

/-- What a call at `now` that hands nothing down adds to a record. -/
structure QuietCall (now : Nat) (tl : List (Tagged Msg)) : Prop where
  times : ∀ v ∈ tl.map Tagged.ev, (∀ tx more, v ≠ .entry (.sent tx more)) → ∀ e ∈ entries [v], e.time = now
  after : ∀ e ∈ entries (tl.map Tagged.ev), now ≤ e.time
  /-- It brought one segment or one hard ICMP error at most. -/
  single : (tl.map Tagged.ev).countP (Heard ·) ≤ 1
  /-- None of ours is a SYN. -/
  synless : ∀ tx more, .entry (.sent tx more) ∈ tl.map Tagged.ev → tx.seg.header.flags.syn = false
  /-- A segment of ours is a reset that waits. -/
  sent : ResetsWait (tl.map Tagged.ev)

/-- One segment is no two events. -/
private theorem heard_twice {a b : List (Ev Msg)} (single : (tl₂.map Tagged.ev).countP (Heard ·) ≤ 1)
    (split : tl₂.map Tagged.ev = a ++ b) {v w : Ev Msg} (first : v ∈ a) (heard : Heard v)
    (last : w ∈ b) (heard' : Heard w) : False := by
  rw [split, List.countP_append] at single
  have := List.countP_pos_iff (p := (decide <| Heard ·)).mpr ⟨v, first, by simpa using heard⟩
  have := List.countP_pos_iff (p := (decide <| Heard ·)).mpr ⟨w, last, by simpa using heard'⟩
  omega

/-- A connection that is new in the call sent no SYN. -/
theorem QuietCall.no_syn (call : QuietCall now tl) (r : CodeRead cfgOf secret tolPpm tl₁ zs s h) {z : Inc Msg} (inside : z ∈ zs)
    (new : ∀ v ∈ z.own, v ∈ tl.map Tagged.ev) (plain : ∀ e, .rebuilt e ∉ z.own) : ourSyns z.proto = [] := by
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨_, -, -, trace⟩ := r.reads.2.2.2.2.2.2.2.2 z inside
  refine List.eq_nil_iff_forall_not_mem.mpr fun seg syn => ?_
  obtain ⟨among, syn⟩ := List.mem_filter.mp syn
  obtain ⟨tx, sent, rfl⟩ := List.mem_map.mp among
  obtain ⟨e, sent, is⟩ := List.mem_filterMap.mp sent
  obtain rfl : e = .sent tx := by cases e <;> cases is; rfl
  rw [proto_eq_carried_append_pevs, carried_quiet r.reads r.stays r.cleanListen atZ, List.nil_append] at sent
  obtain ⟨_, own | own, _, rfl⟩ := event_of_proj (fun e there => trace.1 e (by
    rw [Conn.log, entries_append]; exact List.mem_append_right _ there)) sent
  · exact Bool.false_ne_true ((call.synless tx _ (new _ own)).symm.trans syn)
  · exact plain _ own

/-- What stands before the end of a connection by R2 is no segment of ours: one would answer a segment, or be that of an ABORT. -/
private theorem QuietCall.silent {m₁ m₂ later : List (Ev Msg)} {t : Nat} (call : QuietCall now tl₂)
    (parts : tl₂.map Tagged.ev = (m₁ ++ .entry (.wire (.closed t .toListenTimeout)) :: m₂) ++ later) (alone : ∀ v ∈ m₁, ¬ Heard v)
    (plain : ∀ e, .rebuilt e ∉ m₁) (going : ∀ time, .entry (.wire (.closed time .abort)) ∉ m₁) :
    ∀ e ∈ entries m₁, ∀ tx more, e ≠ .sent tx more := by
  rintro _ there tx more rfl
  obtain ⟨v, inside, of_⟩ := TcpLayerReceiveGives.mem_entries.mp there
  cases v with
  | rebuilt e => exact plain e inside
  | dropped | reset => simp [entries] at of_
  | entry e =>
    obtain rfl : _ = e := by simpa [entries] using of_
    obtain ⟨u, w, rfl⟩ := List.append_of_mem inside
    rcases call.sent u tx more (w ++ .entry (.wire (.closed t .toListenTimeout)) :: m₂ ++ later)
      (by rw [parts]; simp only [List.append_assoc, List.cons_append]) with ⟨front, _, rfl, -, ⟨r, got, rfl⟩ | ⟨time, _, ends⟩⟩
    · exact alone (.entry (.received r got)) (by simp) trivial
    · cases w with
      | nil => cases ends
      | cons => cases ends; exact going time (by simp)

/-- The wait of a connection that is new in a call at `now` begins there. -/
theorem waits_from_new (r : CodeRead cfgOf secret tolPpm tl zs s h) {k : Nat} {z : Inc Msg} (atZ : zs[k]? = some z)
    (new : ∀ v ∈ z.own, ∀ e ∈ entries [v], now ≤ e.time) : WaitsFrom z.agreed (entries z.log) now := by
  intro y since _ clock
  refine TcpLayerTopTimersRtoRfc.ordinary_rto_time (at_ := (now ≤ ·)) (fun e there starts => ?_) clock
  have own (v) (inside : v ∈ z.own) (of_ : e ∈ entries [v]) := new v inside e of_
  rw [Conn.log, entries_append] at there
  rcases List.mem_append.mp there with carried | there
  · have quiet := List.filterMap_eq_nil_iff.mp (carried_quiet r.reads r.stays r.cleanListen atZ) _ carried
    cases e with
    | sent | received => cases quiet
    | lowerDeferred t seq syn =>
      have there := put_off_own r atZ (show _ ∈ entries z.log by
        rw [Conn.log, entries_append]; exact List.mem_append_left _ carried)
      exact own _ there (List.mem_singleton_self _)
    | _ => cases starts
  · obtain ⟨v, inside, of_⟩ := TcpLayerReceiveGives.mem_entries.mp there
    exact own v inside of_

/-- R2 does not end the connection in the call. -/
private theorem not_timed_out (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂) (call : QuietCall now tl₂) {c₀ y : Inc Msg}
    (last₀ : xs.getLast? = some c₀) (live₀ : ended c₀.proto = false)
    (pending : NoPendingR2Timeout tcpEndpointConfig c₀.agreed (entries c₀.log)) {k : Nat} (atEnd : xs.length = k + 1)
    (atY : ys[k]? = some y) {mine m₁ m₂ later : List (Ev Msg)} {t : Nat}
    (events : proj (entries mine) = c₀.proto)
    (ownY : y.own = mine ++ (m₁ ++ .entry (.wire (.closed t .toListenTimeout)) :: m₂))
    (parts : tl₂.map Tagged.ev = (m₁ ++ .entry (.wire (.closed t .toListenTimeout)) :: m₂) ++ later)
    (before : ((ys.take k).map fun z => z.own).flatten ++ mine = tl₁.map Tagged.ev)
    (alone : ∀ v ∈ m₁, ¬ Heard v) (plain : ∀ e, .rebuilt e ∉ m₁)
    (waits : (∀ {v}, v ∈ later → ∀ e ∈ entries [v], now ≤ e.time) → WaitsFrom c₀.agreed (entries c₀.log) now)
    (scale : windowScaleSeen c₀.proto = true → c₀.agreed.sndShift = y.agreed.sndShift) : False := by
  obtain rfl : t = now := call.times (.entry (.wire (.closed t .toListenTimeout))) (by simp [parts]) (by simp) _ (.head _)
  obtain ⟨front₀, front, tail, log₀, log, one_, two_, -⟩ := log_before_at one.reads two.reads one.stays two.stays
    one.cleanReopen one.cleanListen two.cleanListen one.openFirst two.openFirst one.passiveFirst two.passiveFirst
    one.noPassiveIcmp two.noPassiveIcmp one.timer two.timer last₀ atEnd atY (i := mine.length) (by
      rw [ownY, List.take_left' rfl]
      exact before.symm)
  rw [ownY, List.take_left' rfl] at log
  obtain ⟨_, _, _, trace₀⟩ := one.reads.2.2.2.2.2.2.2.2 c₀ (List.mem_of_getLast? last₀)
  obtain ⟨_, _, _, trace⟩ := two.reads.2.2.2.2.2.2.2.2 y (List.mem_of_getElem? atY)
  have split : entries y.log =
      entries front ++ entries tail ++ entries m₁ ++ .wire (.closed t .toListenTimeout) :: entries m₂ := by
    rw [show y.log = (y.carried ++ mine) ++ _ by rw [List.append_assoc, ← ownY]; rfl, log]; simp [entries_append, entries]
  have logs₀ : entries c₀.log = entries front₀ ++ entries tail := by rw [log₀, entries_append]
  have same : proj (entries front₀ ++ entries tail) = proj (entries front ++ entries tail) := by
    rw [← logs₀, ← entries_append, ← log, entries_append, proj_append, events,
      carried_quiet two.reads two.stays two.cleanListen atY, List.nil_append]; rfl
  have valid := trace.valid_trace
  rw [split] at trace
  rw [split, SendStream.proj_append] at valid
  have going (time cause) (closed : .wire (.closed time cause) ∈ entries m₁) : False :=
    Bool.false_ne_true ((ended_prefix_false valid (List.cons_ne_nil _ _)).symm.trans
      (TcpLayerTopHandshakeSynSentEstProcRow.ended_of_closed (List.mem_append_right _ closed)))
  have silent := call.silent parts alone plain fun time closed => going time _ (mem_entries (.inl rfl) closed)
  have began := waits fun inside e of_ =>
    call.after e (parts ▸ TcpLayerReceiveGives.mem_entries.mpr ⟨_, List.mem_append_right _ inside, of_⟩)
  rw [logs₀] at trace₀ pending began
  refine no_syn_timeout trace₀ trace (logs₀ ▸ live₀) pending two_.1
    (views_along (fun both => scale (by rwa [← logs₀] at both)) same (one_.2.trans two_.2.symm)
      (fronts_view trace₀ (by simpa only [List.append_assoc] using trace) one_.1 two_.1))
    began (fun e there x is => ?_) going
    (fun e there => ?_)
    fun u early t seq none_ => no_text_put_off two atY (early.trans (split ▸ List.prefix_append _ _)) none_ t seq
  · cases e with
    | sent tx more => exact silent _ there tx more rfl
    | wire w => cases is; exact trace.1 (.wire (.sent x)) (by simp [there])
    | user _ call => cases call <;> cases is
    | _ => cases is
  · obtain ⟨v, inside, of_⟩ := TcpLayerReceiveGives.mem_entries.mp there
    exact call.times v (by simp [parts, inside]) (fun tx more is => silent _ (mem_entries (.inl is) inside) tx more rfl) e of_

/-- **The connection that is being opened is still there after the call.** -/
theorem still_open (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂)
    (call : QuietCall now tl₂) {c₀ c : Inc Msg}
    (last₀ : xs.getLast? = some c₀) (live₀ : ended c₀.proto = false) (known₀ : (peerSyn c₀.proto).isSome = true)
    (last : ys.getLast? = some c) (known : (peerSyn c.proto).isSome = true)
    (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true)
    (pending : NoPendingR2Timeout tcpEndpointConfig c₀.agreed (entries c₀.log))
    (waits : WaitsFrom c.agreed (entries c.log) now → WaitsFrom c₀.agreed (entries c₀.log) now)
    (scale : ∀ y ∈ ys, c₀.proto <+: y.proto → windowScaleSeen c₀.proto = true → c₀.agreed.sndShift = y.agreed.sndShift)
    (heeds : (∀ v ∈ c.own, v ∈ tl₂.map Tagged.ev) → ∀ t e, (tl₁.map Tagged.ev).getLast? = some (.entry (.icmp t e)) →
      TcpLayerHandshakeStays.Fatal e → e.seqInFlight c₀.agreed c₀.proto = false) : xs.length = ys.length := by
  have at₀ : xs[xs.length - 1]? = some c₀ := by rwa [← List.getLast?_eq_getElem?]
  have quiet₀ := carried_quiet one.reads one.stays one.cleanListen at₀
  have proto₀ : c₀.proto = pevs c₀ := by rw [proto_eq_carried_append_pevs, quiet₀, List.nil_append]
  obtain ⟨y, p, ext, mine, later, atY, -, rel, whole, own, -, -, laterIs, told, events, -⟩ :=
    cut one.reads two.reads one.cleanReopen one.cleanListen last₀ fun none_ => by simp [proto₀, none_, peerSyn, rxs] at known₀
  have protoY : y.proto = c₀.proto ++ ext := by
    rw [proto_eq_carried_append_pevs, carried_quiet two.reads two.stays two.cleanListen atY, List.nil_append, own, proto₀]
  have atEnd : xs.length - 1 + 1 = xs.length := Nat.sub_add_cancel (List.length_pos_of_mem (List.mem_of_getElem? at₀))
  have insideY := (List.getElem?_eq_some_iff.mp atY).1
  by_contra other
  have more : xs.length < ys.length := by omega
  -- The connection of `xs` ended in the call.
  obtain ⟨_, -, -, trace⟩ := two.reads.2.2.2.2.2.2.2.2 y (List.mem_of_getElem? atY)
  have over := ended_of_lt_pred two.reads.2.1 atY (by omega)
  obtain ⟨ext, e, is⟩ := List.eq_nil_or_concat ext |>.resolve_left fun none_ => by
    rw [protoY, none_, List.append_nil, live₀] at over
    cases over
  rw [List.concat_eq_append] at is
  subst is
  have last_ : y.proto = (c₀.proto ++ ext) ++ [e] := by rw [protoY, List.append_assoc]
  obtain ⟨m, ownY, parts⟩ : ∃ m, y.own = mine ++ m ∧ tl₂.map Tagged.ev = m ++ later := by
    rcases List.append_eq_append_iff.mp told with ⟨m, short, -⟩ | ⟨m, ownY, parts⟩
    · have := congrArg (fun l => (proj (entries l)).length) short
      simp only [entries_append, proj_append, events, List.length_append] at this
      rw [show proj (entries y.own) = _ from own] at this
      simp only [List.length_append, List.length_singleton] at this
      omega
    · exact ⟨m, ownY, parts⟩
  have extIs : proj (entries m) = ext ++ [e] := by
    have := own
    rw [show pevs y = proj (entries y.own) from rfl, ownY, entries_append, proj_append, events] at this
    exact List.append_cancel_left this
  have before : ((ys.take (xs.length - 1)).map fun z => z.own).flatten ++ mine = tl₁.map Tagged.ev := by
    have parts' := two.reads.2.2.2.2.2.1
    rw [List.map_append, ← List.take_append_drop (xs.length - 1) ys, List.drop_eq_getElem_cons (by omega),
      (List.getElem?_eq_some_iff.mp atY).2, atEnd, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, ← laterIs, told, ← List.append_assoc] at parts'
    exact (List.append_cancel_right parts').symm
  -- The new connection heard the segment of the call.
  have atC : ys[ys.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have ownC (v) (here : v ∈ c.own) : v ∈ later := laterIs ▸ List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.mem_of_getElem?
    (List.getElem?_drop.trans (by rw [show xs.length + (ys.length - 1 - xs.length) = ys.length - 1 by omega]; exact atC))), here⟩
  obtain ⟨w, inC, heard⟩ : ∃ w ∈ c.own, Heard w := by
    obtain ⟨rx, taken⟩ := Option.isSome_iff_exists.mp known
    rw [proto_eq_carried_append_pevs, carried_quiet two.reads two.stays two.cleanListen atC, List.nil_append] at taken
    obtain ⟨_, -, -, trace⟩ := two.reads.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? atC)
    obtain ⟨_, inside | inside, m, rfl⟩ := event_of_proj (fun e there => trace.1 e (by
      rw [Conn.log, entries_append]; exact List.mem_append_right _ there)) (received_of_rxs (List.mem_of_find?_eq_some taken))
    · exact ⟨_, inside, trivial⟩
    obtain ⟨a, b, split⟩ := List.append_of_mem inside
    obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
    obtain ⟨_, _, y, my, rest, rfl⟩ := two.cookies.acked ((front.map fun z => z.own).flatten ++ a) rx m b (by
      rw [two.reads.2.2.2.2.2.1]; simp [split])
    exact ⟨.entry (.received y my), by rw [split]; simp, trivial⟩
  have alone (v) (here : v ∈ m) : ¬ Heard v := fun first => heard_twice call.single parts here first (ownC w inC) heard
  -- None of its own events of the call is one rebuilt from a cookie.
  have opened (r more) : .rebuilt (.received r more) ∉ m := fun here => by
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem here
    have unheard := (two.listened y (List.mem_of_getElem? atY) (mine ++ m₁) m₂ r more (by rw [ownY, List.append_assoc])).1
    exact Bool.false_ne_true (unheard.symm.trans (by
      rw [entries_append, proj_append, events, ← proto₀]; exact peerSyn_isSome_mono _ _ known₀))
  have plain (e) : .rebuilt e ∉ m := fun here => by
    obtain ⟨r, more, rfl⟩ | ⟨tx, more, rfl⟩ := rebuilt_segment_of_reads two.reads atY (e := e)
      (List.mem_append_right _ (ownY ▸ List.mem_append_right _ here))
    · exact opened r more here
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem here
    obtain ⟨front, r, more', is⟩ := two.cookies.opened (tl₁.map Tagged.ev ++ m₁) tx more (m₂ ++ later) (by
      rw [List.map_append, parts]; simp)
    rcases List.eq_nil_or_concat m₁ with rfl | ⟨m₁, v, rfl⟩
    · obtain ⟨_, _, _, _, _, no⟩ := one.cookies.acked front r more' [] (by simpa using is)
      cases no
    · rw [List.concat_eq_append, ← List.append_assoc] at is
      obtain ⟨-, same⟩ := List.append_inj' is rfl
      exact opened r more' (by rw [← List.singleton_inj.mp same]; simp)
  have logY : y.log = (y.carried ++ mine) ++ m := by rw [List.append_assoc, ← ownY]; rfl
  have shape : ShapeOk (entries m) := fun e there => trace.1 e (by rw [logY, entries_append]; exact List.mem_append_right _ there)
  have atW : ys[xs.length - 1 + 1]? = some (ys[xs.length]) := by rw [atEnd]; exact List.getElem?_eq_getElem more
  have listens := (next_start two.reads two.stays atY atW).resolve_left (later_not_fresh two.reads two.openFirst two.passiveFirst
    last (begun_not_fresh two.reads two.openFirst two.passiveFirst begun) atW)
  have shown : e ∈ proj (entries m) := extIs ▸ by simp
  rcases nextStart_listen_cases _ _ listens with ⟨q, z, is, -⟩ | ⟨q, t, is⟩ | ⟨q, t, is⟩ <;>
    obtain ⟨rfl, same⟩ := List.append_inj' (last_.symm.trans is) rfl <;> cases same
  · -- A segment did it.
    obtain ⟨_, here | here, _, rfl⟩ := event_of_proj shape shown
    · exact alone _ here trivial
    · exact plain _ here
  · -- R2 did.
    obtain ⟨_, here | here, rfl⟩ := event_of_proj shape shown
    · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem here
      exact not_timed_out one two call last₀ live₀ pending atEnd.symm atY (by rw [events, proto₀]) ownY parts before
        (fun v there => alone v (List.mem_append_left _ there)) (fun e there => plain e (List.mem_append_left _ there))
        (fun old => waits (waits_from_new two atC fun v inside e of_ => old (ownC v inside) e of_))
        (scale y (List.mem_of_getElem? atY) ⟨_, protoY.symm⟩)
    · exact plain _ here
  · -- An ICMP error did. It was not of this call, since the segment was.
    obtain ⟨_, here | here, rfl⟩ := event_of_proj shape shown
    · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem here
      obtain ⟨front, e, last, hard, flight⟩ := two.quoted _ y atY (mine ++ m₁) _ m₂ (by rw [ownY, List.append_assoc])
      rcases List.eq_nil_or_concat m₁ with rfl | ⟨m₁, v, rfl⟩
      · rw [List.append_nil] at last flight
        have front₁ : ((ys.take (xs.length - 1)).map fun z => z.own).flatten ++ mine = tl₁.map Tagged.ev := before
        rw [front₁] at last
        have events : proj (entries (y.carried ++ mine)) = c₀.proto := by
          rw [entries_append, proj_append, events, ← proto₀, carried_quiet two.reads two.stays two.cleanListen atY, List.nil_append]
        have none_ := heeds (fun v there => parts ▸ List.mem_append_right _ (ownC v there)) t e (by rw [last]; simp) hard
        unfold IcmpError.seqInFlight at flight none_
        rw [events, ← TcpLayerNothingLeft.sndState_same_shift (scale y (List.mem_of_getElem? atY) ⟨_, protoY.symm⟩)] at flight
        exact Bool.false_ne_true (none_.symm.trans flight)
      · rw [List.concat_eq_append, ← List.append_assoc, ← List.append_assoc] at last
        obtain ⟨-, same⟩ := List.append_inj' last rfl
        exact alone (.entry (.icmp t e)) (by simp [List.singleton_inj.mp same]) hard.1
    · exact plain _ here

end TcpTop
