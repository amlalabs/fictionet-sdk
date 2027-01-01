import LayerRfc.Restrict
import TcpLayer.Effect.RowKept.Output.Sent
import TcpLayer.Effect.RowKept.User.StartSending
import TcpLayer.Effect.Tcp.MarkKept
import TcpLayer.Effect.Tcp.PlanRowNumbered
import TcpLayer.Lemmas.Queue.PrepareLesson
import TcpLayer.Lemmas.NoHangs.KeepsSettle
import TcpLayer.Lemmas.Timers.Row.Emit.PrepareRowOrigin
import TcpLayer.Top.Calls.UnsentDial
import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Wake.TextQuiet
import TcpLayer.Top.Wake.TextTimedCall

/-! # The host marks a dial that has no number yet

An OPEN marks the host, and only `held_text_waits`, which numbers the dials, takes the mark away. The layer below puts
off only a row that was planned, and that row has its number, so a dial that has none sent nothing either. Every call of
the layer and of its API keeps this (`dials_marked_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s₀ s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {now : U64}

/-- A row that listens was opened passively. A dial that has no number yet sent nothing, and in SYN-SENT it is not put
off and the host marks it. -/
def DialsMarked (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → PassiveListen row ∧ (Unnumbered row → SentNothing row ∧
    (row.incarnation.state = .SynSent → s.text_untimed = true ∧ ¬ Marked row))

/-- What `DialsMarked` needs of a step from `old` to `row`: a dial in `row` that has no number is new, and `mark` is the
host's mark for it, or it had none in `old`. -/
structure DialKept (mark : Bool) (old row : conn.Conn Bf Rn) : Prop where
  listens : PassiveListen old → PassiveListen row
  dial : PassiveListen old → Unnumbered row → (SentNothing row ∧ mark = true ∧ ¬ Marked row) ∨
    Unnumbered old ∧ (SentNothing old → SentNothing row) ∧
      (row.incarnation.state = .SynSent → old.incarnation.state = .SynSent) ∧ (Marked row → Marked old)

theorem DialKept.refl {mark : Bool} (row : conn.Conn Bf Rn) : DialKept mark row row :=
  ⟨id, fun _ due => .inr ⟨due, id, id, id⟩⟩

/-- A step that opens nothing and sends nothing. -/
theorem DialKept.of_kept {mark : Bool} {seat : Seat} {old row : conn.Conn Bf Rn} (number : NumberKept seat row old)
    (put : MarkKept row old) (opens : ¬ seat.opens) (sends : ¬ seat.sends) : DialKept mark old row :=
  ⟨number.listens, fun passive due =>
    have ⟨was, dials, nothing⟩ := (number.dial passive due).resolve_left opens
    .inr ⟨was, nothing.resolve_left sends, dials, fun marked => (put marked).1⟩⟩

/-- A step after which the row is no dial without a number. -/
theorem DialKept.of_numbered {mark : Bool} {old row : conn.Conn Bf Rn} (listens : PassiveListen old → PassiveListen row)
    (numbered : PassiveListen old → ¬ Unnumbered row) : DialKept mark old row :=
  ⟨listens, fun passive due => (numbered passive due).elim⟩

/-- A step that opens nothing makes no dial without a number. -/
private theorem numbered_stays {seat : Seat} {old row : conn.Conn Bf Rn} (number : NumberKept seat row old)
    (opens : ¬ seat.opens) (numbered : ¬ Unnumbered old) (passive : PassiveListen old) : ¬ Unnumbered row :=
  fun due => numbered ((number.dial passive due).resolve_left opens).1

theorem DialsMarked.of_rows (marked : DialsMarked mem s) (mark : s.text_untimed = true → s'.text_untimed = true)
    (back : ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧ DialKept s'.text_untimed old row) :
    DialsMarked mem s' := fun i row slot => by
  obtain ⟨old, prior, kept⟩ := back i row slot
  obtain ⟨passive, dials⟩ := marked i old prior
  refine ⟨kept.listens passive, fun due => ?_⟩
  rcases kept.dial passive due with ⟨nothing, on, free⟩ | ⟨was, nothing, dialled, put⟩
  · exact ⟨nothing, fun _ => ⟨on, free⟩⟩
  · exact ⟨nothing (dials was).1, fun state => ((dials was).2 (dialled state)).imp mark (· ∘ put)⟩

/-- What a call that opens nothing and sends nothing keeps of the rows. -/
theorem kept_back (kept : HostKept mem ⟨0, False, False, True⟩ s s') (i : Usize) (row : conn.Conn Bf Rn)
    (slot : SlotSome mem s' i row) : ∃ old, SlotSome mem s i old ∧ DialKept s'.text_untimed old row := by
  obtain ⟨n, counted, inside, read⟩ := slot
  obtain ⟨old, prior, mark, -, number⟩ := kept.table.rows i row read
  exact ⟨old, ⟨n, kept.table.count.symm.trans counted, inside, prior⟩, .of_kept number mark id id⟩

theorem DialsMarked.of_kept (marked : DialsMarked mem s) (kept : HostKept mem ⟨0, False, False, True⟩ s s')
    (mark : s'.text_untimed = s.text_untimed) : DialsMarked mem s' :=
  marked.of_rows mark.trans (kept_back kept)

/-- The setting that offers ECN. -/
private theorem DialKept.of_offer {mark : Bool} {iR iM eR eM} {old row : conn.Conn Bf Rn} {at_ : U64}
    (applied : conn.Conn.apply_setting iR iM eR eM { old with now := at_ } (.Ecn true) = ok row) :
    DialKept mark old row := by
  rw [TcpLayerTopHandshakeRowSpecs.apply_setting_ecn_readback] at applied
  rcases TcpLayerWalk.ite_cases applied with ⟨-, refresh⟩ | ⟨-, same⟩
  · have kept := «fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := default) refresh
    have made : DialKept mark _ row := .of_kept kept.number kept.mark id id
    exact ⟨made.listens, made.dial⟩
  · obtain rfl := Library.ok_inj same
    exact ⟨id, fun _ due => .inr ⟨due, id, id, id⟩⟩

/-- The row that an active OPEN writes. -/
private theorem DialKept.of_open {iR iM eR eM} {old row : conn.Conn Bf Rn} {ends now generation mtu}
    (run : user.Conn.open_active_with_mtu iR iM eR eM old ends now generation mtu = ok (.Ok (), row)) :
    DialKept true old row := by
  cases (TcpEffect.open_active_with_mtu_effect iR iM eR eM old ends now generation mtu _).mp run with
  | opened _ _ _ _ _ _ starts _ refresh =>
    have unmarked := fun marked => start_sending_unmarked starts
      ((«fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := default) refresh).mark marked).1
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact ⟨nofun, fun _ _ => .inl
      ⟨(congrArg UScalar.val (TcpEffect.start_sending_fresh starts).2.2.2).le, rfl, unmarked⟩⟩

private theorem open_rows (laws : TcpStorageLaws mem) {at_ : Usize} {la ra : fictionet_core.addresses.Address}
    {lp rp : U16} {mtu : U32} {answer}
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (answer, s')) :
    RowsRel mem (fun _ => DialKept s'.text_untimed) s s' := by
  rcases open_active_rows laws run with ⟨-, same⟩ | ⟨-, _, _, _, _, _, _, _, -, -, taken, select, opened, written, marks⟩
  · exact .of_rows (fun _ => .refl) same
  · rw [marks]
    refine (RowsRel.of_resetsTaken taken).comp (S := fun _ => DialKept true)
      (.of_write laws select written (fun _ => .refl) (.of_open opened)) ?_
    rintro _ _ _ _ (rfl | rfl) kept <;> exact ⟨kept.listens, kept.dial⟩

/-- The two calls of the application that do not keep the host: one that dials, and one that offers ECN. -/
private theorem dial_or_offer_rows (laws : TcpStorageLaws mem) {call answer} (which : OffersEcn call ∨ Dials call)
    (run : Tcp.host_call mem s now call = ok (answer, s')) :
    RowsRel mem (fun _ => DialKept s'.text_untimed) s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine (RowsRel.of_rows (R := fun _ old row => row = old) (fun _ _ => rfl) (step_clock_rows clock).1).comp
    (S := fun _ => DialKept s'.text_untimed) ?_ fun _ _ _ _ same kept => same ▸ kept
  rcases which with ⟨_, rfl⟩ | dials
  · exact .of_host_set laws (fun _ => .refl) (fun _ _ applied =>
      have kept := DialKept.of_offer applied; ⟨kept, kept.listens, kept.dial⟩) run
  · cases call <;> first
      | exact dials.elim
      | exact open_rows laws run

/-- A call of the application. -/
theorem DialsMarked.of_host_call (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : TcpSettleCall} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s')) : DialsMarked mem s' := by
  refine marked.of_rows (call_keeps_mark laws run) ?_
  by_cases which : ∃ call, q = .inl call ∧ (OffersEcn call.1 ∨ Dials call.1)
  · obtain ⟨⟨call, _⟩, rfl, which⟩ := which
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    unfold TcpProtoSpec.HostCalls.inPlaceCall at inner
    have rows {answer after} := dial_or_offer_rows (s := s) (s' := after) (now := now) (answer := answer) laws which
    cases call <;> dsimp only at inner <;> first
      | (obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
         obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
         exact (rows host).back)
      | simp [OffersEcn, Dials] at which
  · obtain ⟨-, _, inv, -⟩ := rel
    have rows := (settle_call_rows (scope := ⟨0, False, False, True⟩) inv run
      (fun call is offers => which ⟨call, is, .inl offers⟩) fun call is dials => which ⟨call, is, .inr dials⟩).2
    exact fun i row slot => (rows i row slot).imp fun _ => .imp_right fun ⟨mark, number⟩ => .of_kept number mark id id

/-- The row that `prepare` chose has its number. -/
theorem prepared_numbered (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (marked : DialsMarked mem s) {i : Usize} {row : conn.Conn Bf Rn} (chosen : s.prepared = .Row i)
    (slot : SlotSome mem s i row) : ¬ Unnumbered row := fun due => by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prep.symm.trans again)
  obtain ⟨_, slot', -, -, -, -, -, -, _, -, -, -, _, _, plans⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd i base.toRel prep chosen chose.toRel
  obtain rfl := SlotSome.unique slot slot'
  obtain ⟨-, -, ready⟩ := TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now base.toRel prep
  rcases ready hd rfl with reset | ⟨_, _, chosen', slot', ready⟩
  · exact nomatch chosen.symm.trans reset
  obtain rfl := Prepared.Row.inj (chosen.symm.trans chosen')
  obtain rfl := SlotSome.unique slot slot'
  have open_ : row.state ≠ .Closed := fun closed => by simpa [HasFourTuple, closed] using ready.live
  obtain ⟨passive, dials⟩ := marked i row slot
  obtain ⟨state, -, -, max⟩ := unsent_dial chose slot open_ passive due (dials due).1
  obtain ⟨_, _, plan⟩ := plans.last_run
  exact Bool.false_ne_true ((TcpEffect.plan_row_numbered plan).symm.trans
    ((TcpEffect.synUnsent_true _).mpr ⟨due.1, .inl state, max⟩))

/-- `deferred`, on a host whose chosen row has its number. -/
private theorem DialsMarked.of_deferred (marked : DialsMarked mem s) (laws : TcpStorageLaws mem)
    (numbered : ∀ i row, s.prepared = .Row i → SlotSome mem s i row → ¬ Unnumbered row)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : DialsMarked mem s' := by
  refine marked.of_rows (congrArg Prod.snd (TcpEffect.PathLesson.deferred_keeps_aside mem run)).trans
    fun i row slot => ?_
  obtain ⟨old, prior, same | ⟨chosen, _, arm, rfl⟩⟩ := (RowsRel.of_deferred laws run).back i row slot
  · exact ⟨old, prior, same ▸ .refl _⟩
  · have number := («fictionet_layer_tcp.output.Conn.arm_deferred_first» (seat := default) arm).number
    have some_ := numbered_stays number id (numbered i old chosen prior)
    exact ⟨old, prior, .of_numbered number.listens some_⟩

/-- What `sent` makes of a row that is no dial without a number. -/
private theorem sent_numbered {iR iM eR eM} {old row : conn.Conn Bf Rn} {built time}
    (sent : output.Conn.sent iR iM eR eM old built time = ok row) (numbered : ¬ Unnumbered old) :
    (PassiveListen old → PassiveListen row) ∧ (PassiveListen old → ¬ Unnumbered row) :=
  have number :=
    («fictionet_layer_tcp.output.Conn.sent» (seat := { (default : Seat) with sends := True }) sent trivial).number
  ⟨number.listens, numbered_stays number id numbered⟩

private theorem DialsMarked.of_grow_sent (laws : TcpStorageLaws mem) (marked : DialsMarked mem s) {chosen : Prepared}
    (run : Tcp.grow_sent mem s chosen = ok s') : DialsMarked mem s' :=
  marked.of_kept (.of_grow_sent laws run) (by rw [TcpEffect.Tcp.grow_sent_rest mem run])

/-- The segment that `prepare` chose goes. -/
private theorem DialsMarked.of_emit (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out')) :
    DialsMarked mem s' := by
  have ⟨_, _, base, _⟩ := rel
  obtain ⟨_, run, grow⟩ := TcpEffect.Tcp.layer_emit_ok.mp run
  refine DialsMarked.of_grow_sent laws ?_ grow
  refine marked.of_rows (congrArg Prod.snd (TcpEffect.PathLesson.write_chosen_keeps_aside mem run)).trans fun i row slot => ?_
  obtain ⟨old, prior, rfl | ⟨chosen, _, sent⟩⟩ := (RowsRel.of_written base.toRel prep len run).back i row slot
  · exact ⟨_, prior, .refl _⟩
  · have numbered := prepared_numbered rel prep marked chosen prior
    have made := sent_numbered sent numbered
    exact ⟨old, prior, .of_numbered made.1 made.2⟩

/-- The layer below refuses the segment that `prepare` chose. -/
private theorem DialsMarked.of_unsent (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s') :
    DialsMarked mem s' := by
  have numbered {i row} := prepared_numbered (i := i) (row := row) rel prep marked
  obtain ⟨_, run, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp run
  refine DialsMarked.of_grow_sent laws ?_ grow
  by_cases off : TcpEffect.PutsOff s why
  · exact marked.of_deferred laws (fun _ _ => numbered) ((TcpEffect.Tcp.refused_puts_off off).symm.trans run)
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prep.symm.trans again)
  refine marked.of_rows (congrArg Prod.snd (TcpEffect.PathLesson.refused_keeps_aside mem run)).trans fun i row slot => ?_
  obtain ⟨old, prior, rfl | ⟨_, limited⟩ | ⟨chosen, _, _, sent, rfl⟩⟩ :=
    (RowsRel.of_refused off base.toRel prep chose.toRel run).back i row slot
  · exact ⟨_, prior, .refl _⟩
  · have kept := limit_segment_kept (seat := default) limited
    exact ⟨old, prior, .of_kept (seat := default) kept.number kept.mark id id⟩
  · have made := sent_numbered sent (numbered chosen prior)
    exact ⟨old, prior, .of_numbered made.1 made.2⟩

/-- `waiting_for_v6` and then `deferred`: the segment that `prepare` chose waits for a lookup. -/
theorem DialsMarked.of_waiting (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {named : Tcp M Bf Rn Rw Ow} {token : U128}
    (waits : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok named)
    (run : (tcpTakes mem).LayerInst.deferred named now = ok s') : DialsMarked mem s' := by
  have rows := RowsRel.of_marked laws
    (R := fun old row => DialKept named.text_untimed old row ∧ (Unnumbered row → Unnumbered old))
    (fun _ => ⟨.refl _, id⟩) (fun old => ⟨⟨id, (DialKept.refl old).dial⟩, id⟩) waits
  refine DialsMarked.of_deferred ?_ laws (fun i row chosen slot due => ?_) run
  · exact marked.of_rows (marked_keeps_mark waits).trans fun i row slot =>
      (rows.back i row slot).imp fun _ prior => ⟨prior.1, prior.2.1⟩
  · obtain ⟨old, prior, -, same⟩ := rows.back i row slot
    refine prepared_numbered rel prep marked (.trans ?_ chosen) prior (same due)
    rcases TcpEffect.waiting_v6_effect mem waits with rfl | ⟨_, _, _, -, rfl⟩ <;> rfl

/-- Every call from a host of TCP's relation keeps `DialsMarked`. -/
theorem dials_marked_keeps {Rel : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop}
    (tcp : ∀ {s l h}, Rel s l h → TcpRel mem laws config key cookieKey deviceMtu s l h) :
    KeepsLog (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf deviceMtu) (tcpForm config key cookieKey deviceMtu)
      tcpReadingWithSettle Rel fun s _ _ => DialsMarked mem s where
  grows _ _ _ _ _ marked := marked
  arrive _ _ _ marked run _ _ _ :=
    marked.of_kept (arrive_kept laws trivial run (Nat.zero_le _) (.refl _)) (TcpEffect.PathLesson.arrive_keeps_mark mem run)
  offered _ _ marked run _ _ _ :=
    marked.of_kept (arrive_kept laws trivial run (Nat.zero_le _) (.refl _)) (TcpEffect.PathLesson.arrive_keeps_mark mem run)
  refused _ marked run := by
    obtain rfl := Library.ok_inj ((refused_eq mem _ _ _).symm.trans run)
    exact marked
  call rel marked run := marked.of_host_call (tcp rel) run
  pull rel marked run := marked.of_kept (pull_kept laws (rows_counted (tcp rel)).choose_spec (.refl _) run)
    (congrArg Prod.snd (TcpEffect.PathLesson.pull_keeps_aside mem run))
  header {_ _ _ _ rq _} := nomatch rq
  wrap {_ _ _ _ _ rq _ _} := nomatch rq
  returned {_ _ _ rq _ _ _} := nomatch rq
  want {_ _ _ _ _ rq} := nomatch rq
  prepare rel marked run :=
    marked.of_kept (prepare_kept laws (rows_counted (tcp rel)).choose_spec run (Nat.zero_le _) (.refl _))
      (congrArg Prod.snd (TcpEffect.PathLesson.prepare_keeps_aside mem run))
  emit _ _ rel₀ prep len _ marked run _ _ := marked.of_emit (tcp rel₀) prep len run
  unsent _ _ rel₀ prep _ marked run _ _ := marked.of_unsent (tcp rel₀) prep run
  deferred rel₀ prep _ marked run := marked.of_deferred laws (fun _ _ => prepared_numbered (tcp rel₀) prep marked) run
  unblocked rel marked run := marked.of_kept (unblocked_kept laws (rows_counted (tcp rel)) run)
    (congrArg Prod.snd (TcpEffect.PathLesson.unblocked_keeps_aside mem run))
  release marked run := by
    obtain rfl := Library.ok_inj ((release_eq mem _ _ _).symm.trans run)
    exact marked

#print axioms dials_marked_keeps

end TcpTop
