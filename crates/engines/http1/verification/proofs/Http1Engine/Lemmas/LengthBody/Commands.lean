module
public import Http1Engine.Lemmas.LengthBody.Basics
public import Http1Engine.Effect.Http1.Drive
public import Http1Engine.Effect.Http1.Insert
public import Http1Engine.Effect.Http1.DropOldest
public import Http1Engine.Effect.Http1.ExposeRequestFields
public import Http1Engine.Effect.Http1.StartRequestBody
public import Http1Engine.Effect.Http1.MayCloseLocally
public import Http1Engine.Effect.Http1.Octets
public import Http1Engine.Effect.Http1.EncodeResponse
public import Http1Engine.Effect.Http1.EncodeRequest
public import Http1Engine.Effect.Http1.FinishSending
public import Http1Engine.Effect.Http1.SendData
public import Http1Engine.Effect.Http1.SendEnd
public import Http1Engine.Effect.Http1.StartResponse
public import Http1Engine.Effect.Http1.ResumeAfterConnect
public import Http1Engine.Effect.Http1.ContinueNow
public import Http1Engine.Effect.Http1.SendError
public import Http1Engine.Effect.Http1.Respond
public import Http1Engine.Effect.Http1.ClientRequest
public import Http1Engine.Effect.Http1.SendCloseDelimitedEnd
public import Http1Engine.Effect.Http1.Process
public import Http1Engine.Effect.Http1.Processed
public import Http1Engine.Effect.Http1.ApplicationClose
public import Http1Engine.Effect.Http1.Command
public import Http1Engine.Effect.Http1.ReadRoom
public import Http1Engine.Effect.Http1.New
public import Http1Engine.Effect.Http1.Time
public import Http1Engine.Effect.Http1.TakeBelow
public import Http1Engine.Effect.Http1.SourceDown
public import Http1Engine.Effect.Http1.Pull
public import Http1Engine.Effect.Http1.Advance
@[expose] public section

/-! # Length-body quietness lemmas for application commands

Proves `command_spec` and all command handler quietness lemmas from
`Effect/Http1/{RunsCore,Bookkeeping,RunsSend,Respond,Commands}` with zero unfolds. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem insert_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (head : Option H) :
    Ok (rules.Http1.insert aR aM cB hH kK cC s number head) fun r => Still s r.2 := fun r h => by
  obtain ⟨sc, hu⟩ := http1_insert_sameCore aR aM cB hH kK cC s r.2 number head r.1 h
  exact ⟨Quiet.of_calm (Calm.same sc.config sc.server sc.carry sc.segment sc.decoder sc.reading
    sc.below sc.read (by rw [sc.connection]) hu), sc.read, sc.connection⟩

theorem drop_oldest_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.drop_oldest aR aM cB hH kK cC s) (Still s) := fun s' h => by
  have dm := drop_oldest_meta aR aM cB hH kK cC s s' h
  exact ⟨Quiet.of_calm (Calm.same dm.config dm.server dm.carry dm.segment dm.decoder dm.reading
    dm.below dm.read (by rw [dm.connection]) dm.user), dm.read, dm.connection⟩

theorem start_request_body_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (wait expects : Bool) :
    Ok (rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects)
      (Still s) := fun s' h => by
  have sb := start_request_body_effect aR aM cB hH kK cC s number kind wait expects s' h
  exact ⟨Quiet.of_calm (Calm.same sb.config sb.server sb.carry sb.segment sb.decoder sb.reading
    sb.below sb.read (by rw [sb.connection]) sb.user), sb.read, sb.connection⟩

theorem encode_request_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (line : rules.RequestLine) (room : B) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (wait : Bool) (context : RequestContext) :
    Ok (rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait context)
      fun r => Still s r.2 := fun r h => by
  obtain ⟨sc, hu, -⟩ := encode_request_core aR aM cB hH kK cC s head line room kind wait context r h
  exact Still.of_sameCore sc hu

theorem encode_response_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (response : rules.ResponseMessage) (room : B) (closes : Bool) :
    Ok (rules.Http1.encode_response aR aM cB hH kK cC s head response room closes)
      fun r => Still s r.2 := fun r h => by
  obtain ⟨sc, hu⟩ := encode_response_core aR aM cB hH kK cC s head response room closes r h
  exact Still.of_sameCore sc hu

theorem resume_after_connect_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (connect : Bool) :
    Ok (rules.Http1.resume_after_connect aR aM cB hH kK cC s connect) fun s' =>
      Quiet s s' ∧ s'.connection = s.connection ∧
      (s'.read = s.read ∨ s.read = Read.Paused ∧ (s'.read = Read.Head ∨ s'.read = Read.Discard)) :=
  fun s' h => by
  have hr := resume_after_connect_effect aR aM cB hH kK cC s s' s.rules connect h
  have hstep : ReadStep s.read s'.read ∧
      (s'.read = s.read ∨ s.read = Read.Paused ∧ (s'.read = Read.Head ∨ s'.read = Read.Discard)) := by
    rcases hr.read_cases with heq | ⟨hp, ⟨hd, -⟩ | ⟨hh, -⟩⟩
    · exact ⟨.same heq, Or.inl heq⟩
    · exact ⟨.discard hd, Or.inr ⟨hp, Or.inr hd⟩⟩
    · exact ⟨.resume hp hh, Or.inr ⟨hp, Or.inl hh⟩⟩
  exact ⟨quiet_read_live hr.config hr.server hr.carry hr.segment hr.decoder hr.reading hr.below
    hstep.1 (fun hl => hr.connection ▸ hl) hr.user, hr.connection, hstep.2⟩

theorem continue_now_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) :
    Ok (rules.Http1.continue_now aR aM cB hH kK cC s exchange) (Quiet s) := fun s' h => by
  obtain ⟨r, -, sc, hu⟩ := continue_now_effect aR aM cB hH kK cC s s' exchange h
  exact Quiet.of_calm (Calm.same sc.config sc.server sc.carry sc.segment sc.decoder sc.reading
    sc.below sc.read (by rw [sc.connection]) hu)

theorem start_response_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (cl : Bool) (kind : fictionet_proto_http1.http1.head.BodyKind) (ca : Bool)
    (bytes : fictionet_core.byte_stream.octets.Octets B) :
    Ok (rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes) (Quiet s) :=
  fun s' h => by
  have qmid : ∀ {s3 : Http1 B H K C HEAD LINES PENDING USER WIRE},
      StartResponseMid s s3 cl → Quiet s s3 := fun {s3} m => by
    have hstep : ReadStep s.read s3.read := by
      cases cl
      · exact .same (m.read_keep rfl)
      · exact .discard (m.read_close rfl)
    exact quiet_read_live m.config m.server m.carry m.segment m.decoder m.reading m.below
      hstep (fun hl => m.connection ▸ hl) m.user
  cases start_response_effect aR aM cB hH kK cC s s' number cl kind ca bytes h with
  | closeFinish _ s3 s4 mid hhc hfc =>
    exact (qmid mid).trans ((half_close_quiet aR aM cB hH kK cC s3 s4 hhc).1.trans
      (finish_closure_quiet aR aM cB hH kK cC s4 s' hfc).1)
  | stay _ mid => exact qmid mid
  | body s3 w mid _ eq =>
    subst eq
    exact (qmid mid).trans (by quiet_rfl)

theorem finish_sending_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending) :
    Ok (rules.Http1.finish_sending aR aM cB hH kK cC s w) (Quiet s) := fun s' h => by
  obtain ⟨r1, hfs⟩ := finish_sending_core aR aM cB hH kK cC s w s' h
  have b := hfs.base
  cases hfs.outcome with
  | halfClosed _ hc =>
    have hstep : ReadStep s.read s'.read := by
      rcases hc.read with hr | hr
      · exact .discard hr
      · exact .ended hr
    exact quiet_read_live b.config b.server b.carry b.segment b.decoder b.reading b.below
      hstep (fun hl => hc.connection ▸ hl) hc.user
  | closed _ _ hc =>
    obtain ⟨es, hp, hb⟩ := hc.user_quiet
    exact ⟨es, {
      config := b.config, server := b.server, carry := b.carry, segment := b.segment
      decoder := b.decoder, reading := b.reading, below := b.below
      read := .ended hc.read
      live := fun hl => by rw [hc.not_live] at hl; cases hl
      user := hp
    }, fun e he => (hb e he).1⟩
  | ready _ hr =>
    exact quiet_read_live b.config b.server b.carry b.segment b.decoder b.reading b.below
      (.same hr.read) (fun hl => hr.connection ▸ hl) hr.user
  | handedOver _ ho =>
    obtain ⟨es, hp, hb⟩ := ho.user_quiet
    exact ⟨es, {
      config := b.config, server := b.server, carry := b.carry, segment := b.segment
      decoder := b.decoder, reading := b.reading, below := b.below
      read := .same ho.read
      live := fun hl => by rw [ho.not_live] at hl; cases hl
      user := hp
    }, fun e he => (hb e he).1⟩

theorem send_data_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B) :
    Ok (rules.Http1.send_data aR aM cB hH kK cC s bytes) fun r => Quiet s r.2 := fun r h => by
  cases send_data_core aR aM cB hH kK cC s bytes r h with
  | idle _ sc hu => exact (Still.of_sameCore sc hu).1
  | keep _ _ _ hk =>
    exact quiet_read_live hk.base.config hk.base.server hk.base.carry hk.base.segment
      hk.base.decoder hk.base.reading hk.base.below (.same hk.read)
      (fun hl => hk.connection ▸ hl) hk.user
  | finish _ _ _ _ s1 hfin mid =>
    have q1 : Quiet s s1 := quiet_read_live mid.config mid.server mid.carry mid.segment
      mid.decoder mid.reading mid.below (.same mid.read) (fun hl => mid.connection ▸ hl) mid.user
    exact q1.trans (finish_sending_quiet aR aM cB hH kK cC s1 _ r.2 hfin)

theorem send_end_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (trailers : Option (H × B)) :
    Ok (rules.Http1.send_end aR aM cB hH kK cC s trailers) fun r => Quiet s r.2 := fun r h => by
  rcases send_end_core aR aM cB hH kK cC s trailers r h with ⟨-, sc, hu⟩ | ⟨-, w, s1, hf⟩
  · exact (Still.of_sameCore sc hu).1
  · exact (Still.of_sameCore hf.core hf.user).1.trans
      (finish_sending_quiet aR aM cB hH kK cC s1 w r.2 hf.finish)

theorem respond_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool) :
    Ok (rules.Http1.respond aR aM cB hH kK cC s head response room drain) fun r => Quiet s r.2 :=
  fun r h => by
  cases hsrv : s.server with
  | false =>
    obtain ⟨-, hs'⟩ := respond_client_noop aR aM cB hH kK cC s r.2 hsrv head response room drain r.1 h
    subst hs'; exact Quiet.refl _
  | true =>
    cases respond_server_effect aR aM cB hH kK cC s r.2 hsrv head response room drain r.1 h with
    | refused _ sc hu => exact (Still.of_sameCore sc hu).1
    | upgrade _ _ _ _ s1 s2 s3 _ hu =>
      have q1 := (Still.of_sameCore hu.core1 hu.user1).1
      have q2 := (drop_oldest_quiet aR aM cB hH kK cC _ s2 hu.drop).1
      obtain ⟨_, hsend⟩ := hu.send
      have q3 := (send_quiet aR aM cB hH kK cC s2 _ s3 hsend).1
      obtain ⟨_, hho⟩ := hu.hand_over
      have q4 := (hand_over_quiet aR aM cB hH kK cC s3 _ r.2 hho).1
      exact q1.trans (Quiet.trans (by quiet_rfl) (q2.trans (q3.trans q4)))
    | interim _ _ _ _ _ s1 s2 s3 s4 _ hi =>
      have q1 := (Still.of_sameCore hi.core1 hi.user1).1
      have q2 : Quiet s1 s2 := by
        rcases hi.cont_step with ⟨-, -, hc⟩ | ⟨-, rfl⟩
        · exact continue_now_quiet aR aM cB hH kK cC s1 _ s2 hc
        · exact Quiet.refl _
      have q3 := (active_quiet aR aM cB hH kK cC _ s3 hi.active).1
      obtain ⟨_, hsend⟩ := hi.send
      have q4 := (send_quiet aR aM cB hH kK cC s3 _ s4 hsend).1
      have q5 : Quiet s4 r.2 := by
        rcases hi.after with ⟨-, s5, hhc, hfc⟩ | ⟨-, rfl⟩
        · exact (half_close_quiet aR aM cB hH kK cC s4 s5 hhc).1.trans
            (finish_closure_quiet aR aM cB hH kK cC s5 r.2 hfc).1
        · exact Quiet.refl _
      exact q1.trans (q2.trans (Quiet.trans (by quiet_rfl) (q3.trans (q4.trans q5))))
    | tunnel _ _ _ _ s1 s2 s3 _ ht =>
      have q1 := (Still.of_sameCore ht.core1 ht.user1).1
      have q2 := (drop_oldest_quiet aR aM cB hH kK cC _ s2 ht.drop).1
      obtain ⟨_, hsend⟩ := ht.send
      have q3 := (send_quiet aR aM cB hH kK cC s2 _ s3 hsend).1
      obtain ⟨_, hho⟩ := ht.hand_over
      have q4 := (hand_over_quiet aR aM cB hH kK cC s3 _ r.2 hho).1
      exact q1.trans (Quiet.trans (by quiet_rfl) (q2.trans (q3.trans q4)))
    | final _ _ _ _ _ s1 s2 s3 _ hf =>
      have q1 := (Still.of_sameCore hf.core1 hf.user1).1
      obtain ⟨_, hres⟩ := hf.resume
      have q2 := (resume_after_connect_quiet aR aM cB hH kK cC _ _ s2 hres).1
      have q3 := (drop_oldest_quiet aR aM cB hH kK cC s2 s3 hf.drop).1
      have q4 := start_response_quiet aR aM cB hH kK cC s3 _ _ _ _ _ r.2 hf.start.call
      exact q1.trans (Quiet.trans (by quiet_rfl) (q2.trans (q3.trans q4)))

theorem client_request_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (line : rules.RequestLine) (room : B) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (wait : Bool) (context : RequestContext) :
    Ok (rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait context)
      fun r => Quiet s r.2 := fun r h => by
  cases hsrv : s.server with
  | true =>
    obtain ⟨-, hs'⟩ := client_request_server_noop aR aM cB hH kK cC s r.2 hsrv head line room
      kind wait context r.1 h
    subst hs'; exact Quiet.refl _
  | false =>
    cases client_request_effect aR aM cB hH kK cC s r.2 hsrv head line room kind wait context r.1 h with
    | refused _ sc hu => exact (Still.of_sameCore sc hu).1
    | afterSendReq d =>
      have q1 := (Still.of_sameCore d.core1 d.user1).1
      cases ho1 : d.o1 with
      | none =>
        obtain ⟨-, hs'⟩ := d.on_none ho1
        rw [hs']; exact q1.trans (by quiet_rfl)
      | some num =>
        obtain ⟨kept, ⟨tail⟩⟩ := d.on_some num ho1
        have q2 := (insert_quiet aR aM cB hH kK cC _ num kept (tail.o2, tail.s2) tail.insert_call).1
        rcases tail.after with ⟨-, -, hs'⟩ | ⟨-, -, sc, hu⟩
        · rw [hs']; exact q1.trans (Quiet.trans (by quiet_rfl) q2)
        · have q3 : Quiet tail.s2 r.2 := quiet_read_live sc.config sc.server sc.carry sc.segment
            sc.decoder sc.reading sc.below (.same sc.read) (fun hl => sc.connection ▸ hl) hu
          exact q1.trans (Quiet.trans (by quiet_rfl) (q2.trans q3))

theorem send_close_delimited_end_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.send_close_delimited_end aR aM cB hH kK cC s) fun r => Quiet s r.2 :=
  fun r h => by
  cases hsrv : s.server with
  | false =>
    obtain ⟨-, hs'⟩ := send_close_delimited_end_client_noop aR aM cB hH kK cC s r.2 hsrv r.1 h
    subst hs'; exact Quiet.refl _
  | true =>
    obtain ⟨-, s_hc, hhc, hfc⟩ := send_close_delimited_end_server aR aM cB hH kK cC s r.2 hsrv r.1 h
    exact (half_close_quiet aR aM cB hH kK cC s s_hc hhc).1.trans
      (finish_closure_quiet aR aM cB hH kK cC s_hc r.2 hfc).1

theorem process_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64) :
    Ok (rules.Http1.process aR aM cB hH kK cC s number) fun r => Still s r.2 := fun r h => by
  cases hsrv : s.server with
  | false =>
    obtain ⟨-, hs'⟩ := process_client_noop aR aM cB hH kK cC s r.2 hsrv number r.1 h
    subst hs'; exact Still.refl _
  | true =>
    obtain ⟨r', -, hs'⟩ := process_server_effect aR aM cB hH kK cC s r.2 hsrv number r.1 h
    rw [hs']
    exact ⟨Quiet.of_calm (Calm.same rfl hsrv.symm rfl rfl rfl rfl rfl rfl rfl rfl), rfl, rfl⟩

theorem processed_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64) :
    Ok (rules.Http1.processed aR aM cB hH kK cC s number) fun r => Still s r.2 := fun r h => by
  cases hsrv : s.server with
  | false =>
    obtain ⟨-, hs'⟩ := processed_client_noop aR aM cB hH kK cC s r.2 hsrv number r.1 h
    subst hs'; exact Still.refl _
  | true =>
    obtain ⟨r', -, hs'⟩ := processed_server_effect aR aM cB hH kK cC s r.2 hsrv number r.1 h
    rw [hs']
    exact ⟨Quiet.of_calm (Calm.same rfl hsrv.symm rfl rfl rfl rfl rfl rfl rfl rfl), rfl, rfl⟩

/-- Postcondition of `rules.Http1.stop`. -/
structure StopPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es0 es1 : List (Event B)) : Prop where
  stopped : s'.read = Read.Discard ∨ s'.read = Read.Ended
  calm : Calm s s' (es0 ++ es1)
  benign : ∀ e ∈ es1, Benign e
  events : es0 = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es0 = [Event.Error rd.number Error.Incomplete]
  when_body : ∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
    s.user.len.val < USER.val → es0 = [Event.Error rd.number Error.Incomplete]

/-- `stop`: the message being read is reported `Incomplete` (when the
queue has room), then reading stops and only benign events follow. -/
theorem stop_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.stop aR aM cB hH kK cC s) fun s' =>
      ∃ es0 es1, StopPost s s' es0 es1 := fun s' h => by
  obtain ⟨ht⟩ := stop_effect aR aM cB hH kK cC s s' h
  obtain ⟨es0, hab⟩ := abandon_response_spec aR aM cB hH kK cC s ht.s_ab ht.abandon
  obtain ⟨q2, hr2, -⟩ := half_close_quiet aR aM cB hH kK cC ht.s_ab ht.s_hc ht.half_close
  obtain ⟨q3, hr3⟩ := finish_closure_quiet aR aM cB hH kK cC ht.s_hc s' ht.finish_closure
  obtain ⟨es1, c, b⟩ := q2.trans q3
  refine ⟨es0, es1, {
    stopped := ?_
    calm := hab.calm.trans c
    benign := b
    events := hab.events
    when_body := hab.when_body
  }⟩
  rcases hr3 with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact hr2
  · exact Or.inr e

/-- An application close reported the current body `Incomplete` and stopped reading. -/
structure AbandonStop (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (es : List (Event B)) : Prop where
  body : s.read = Read.Body rd
  calm : Calm s s' (Event.Error rd.number Error.Incomplete :: es)
  benign : ∀ e ∈ es, Benign e
  stopped : s'.read = Read.Discard ∨ s'.read = Read.Ended

theorem application_close_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.application_close aR aM cB hH kK cC s) fun r =>
      Quiet s r.2 ∨ (r.1 = true ∧ ∃ rd es, AbandonStop s r.2 rd es) := fun r h => by
  rcases application_close_effect aR aM cB hH kK cC s r.2 r.1 h with ⟨-, hs'⟩ | ⟨ht, hstop⟩
  · subst hs'; exact Or.inl (Quiet.refl _)
  · obtain ⟨es0, es1, hst⟩ := stop_spec aR aM cB hH kK cC s r.2 hstop
    rcases hst.events with rfl | ⟨rd, hrd, rfl⟩
    · exact Or.inl ⟨es1, hst.calm, hst.benign⟩
    · exact Or.inr ⟨ht, rd, es1, {
        body := hrd, calm := hst.calm, benign := hst.benign, stopped := hst.stopped
      }⟩

/-- An application command never touches the reading state and queues only
benign events, except `Command::Close` (`application_close`), which may
first report the message being read `Incomplete` (`abandon_response`) and
then stops reading (`half_close`). -/
theorem command_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (c : Command B H) :
    Ok (rules.Http1.command aR aM cB hH kK cC s c) fun s' =>
      Quiet s s' ∨ ∃ rd es, AbandonStop s s' rd es := fun s' h => by
  cases http1_command_effect aR aM cB hH kK cC s s' c h with
  | dead hem => exact Or.inl (emit_quiet aR aM cB hH kK cC s _ (by simp [Benign]) s' hem).1
  | live _ done1 s1 disp after =>
    have key : Quiet s s1 ∨ (done1 = true ∧ ∃ rd es, AbandonStop s s1 rd es) := by
      cases disp with
      | request _ _ _ _ _ _ _ _ _ _ _ hcr =>
        exact Or.inl (client_request_quiet aR aM cB hH kK cC _ _ _ _ _ _ _ (done1, s1) hcr)
      | response _ _ _ _ _ _ _ _ _ _ _ hresp =>
        exact Or.inl (respond_quiet aR aM cB hH kK cC _ _ _ _ _ (done1, s1) hresp)
      | content _ _ hsd =>
        exact Or.inl (send_data_quiet aR aM cB hH kK cC _ _ (done1, s1) hsd)
      | finishCloseDelim _ hscde =>
        exact Or.inl (send_close_delimited_end_quiet aR aM cB hH kK cC _ (done1, s1) hscde)
      | finishBody _ hse =>
        exact Or.inl (send_end_quiet aR aM cB hH kK cC _ _ (done1, s1) hse)
      | finishWith _ _ _ hse =>
        exact Or.inl (send_end_quiet aR aM cB hH kK cC _ _ (done1, s1) hse)
      | process _ _ hp =>
        exact Or.inl (process_quiet aR aM cB hH kK cC _ _ (done1, s1) hp).1
      | processed _ _ hp =>
        exact Or.inl (processed_quiet aR aM cB hH kK cC _ _ (done1, s1) hp).1
      | close _ hac =>
        exact application_close_spec aR aM cB hH kK cC _ (done1, s1) hac
    rcases after with ⟨rfl, rfl⟩ | ⟨rfl, tail⟩
    · rcases key with k | ⟨-, k⟩
      · exact Or.inl k
      · exact Or.inr k
    · obtain ⟨e1, hem⟩ := tail.enc_emit
      have q := (emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' hem).1
      rcases key with k | ⟨hc, -⟩
      · exact Or.inl (k.trans (Quiet.trans (by quiet_rfl) q))
      · cases hc

end Http1EngineLengthBody
