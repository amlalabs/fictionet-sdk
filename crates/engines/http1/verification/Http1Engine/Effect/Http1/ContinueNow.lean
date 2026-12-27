module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Send
import all FictionetEngineHttp1.Groups.rules_Http1_continue_now
@[expose] public section

/-! # Effect lemma for `rules.Http1.continue_now` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ContinueNowEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.continue_now`. -/
inductive ContinueNowRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) : Prop where
  | noExchange
      (r : connection.Rules PENDING)
      (hint : connection.Rules.interim_sent s.rules 100#u16 false = ok r)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok none)
      (hs' : s' = { s with rules := r })
  | statusErr
      (r : connection.Rules PENDING) (req : Exchange H) (date : Option (Array U8 29#usize))
      (sl sl1 out out1 : Slice U8) (rc : ResponseContext)
      (ctx : fictionet_proto_http1.http1.send.ServerSendCtx)
      (head : fictionet_core.byte_stream.octets.Short)
      (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hint : connection.Rules.interim_sent s.rules 100#u16 false = ok r)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hdate : rules.Http1.date aR aM cB hH kK cC { s with rules := r } = ok date)
      (hsl : lift (Array.to_slice (Std.Array.empty U8)) = ok sl)
      (hrc : rules.automatic_context = ok rc)
      (hctx : rules.response_context req.request sl rc date false exchange.received = ok ctx)
      (hhead : fictionet_core.byte_stream.octets.Short.new = ok head)
      (hroom : fictionet_core.byte_stream.octets.Short.room head = ok (out, room_back))
      (hsl1 : lift (Array.to_slice (Std.Array.empty U8)) = ok sl1)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        fictionet_proto_http1.http1.start.Version.HTTP_11 100#u16 sl1 = ok (.Err err, e, out1))
      (hs' : s' = { s with encoder := e, rules := r, overrun := true })
  | headErr
      (r : connection.Rules PENDING) (req : Exchange H) (date : Option (Array U8 29#usize))
      (sl sl1 out out1 out2 : Slice U8) (rc : ResponseContext)
      (ctx : fictionet_proto_http1.http1.send.ServerSendCtx)
      (head : fictionet_core.byte_stream.octets.Short)
      (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (u : Unit) (err : fictionet_proto_http1.http1.encoder.Refused)
      (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hint : connection.Rules.interim_sent s.rules 100#u16 false = ok r)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hdate : rules.Http1.date aR aM cB hH kK cC { s with rules := r } = ok date)
      (hsl : lift (Array.to_slice (Std.Array.empty U8)) = ok sl)
      (hrc : rules.automatic_context = ok rc)
      (hctx : rules.response_context req.request sl rc date false exchange.received = ok ctx)
      (hhead : fictionet_core.byte_stream.octets.Short.new = ok head)
      (hroom : fictionet_core.byte_stream.octets.Short.room head = ok (out, room_back))
      (hsl1 : lift (Array.to_slice (Std.Array.empty U8)) = ok sl1)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        fictionet_proto_http1.http1.start.Version.HTTP_11 100#u16 sl1 = ok (.Ok u, e, out1))
      (henc : fictionet_proto_http1.http1.encoder.Encoder.head kK e out1
        (fictionet_proto_http1.http1.send.SendContext.Response ctx)
        fictionet_proto_http1.http1.head.BodyKind.None = ok (.Err err, e1, out2))
      (hs' : s' = { s with encoder := e1, rules := r, overrun := true })
  | zeroLen
      (r : connection.Rules PENDING) (req : Exchange H) (date : Option (Array U8 29#usize))
      (sl sl1 out out1 out2 : Slice U8) (rc : ResponseContext)
      (ctx : fictionet_proto_http1.http1.send.ServerSendCtx)
      (head : fictionet_core.byte_stream.octets.Short)
      (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (u : Unit) (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hint : connection.Rules.interim_sent s.rules 100#u16 false = ok r)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hdate : rules.Http1.date aR aM cB hH kK cC { s with rules := r } = ok date)
      (hsl : lift (Array.to_slice (Std.Array.empty U8)) = ok sl)
      (hrc : rules.automatic_context = ok rc)
      (hctx : rules.response_context req.request sl rc date false exchange.received = ok ctx)
      (hhead : fictionet_core.byte_stream.octets.Short.new = ok head)
      (hroom : fictionet_core.byte_stream.octets.Short.room head = ok (out, room_back))
      (hsl1 : lift (Array.to_slice (Std.Array.empty U8)) = ok sl1)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        fictionet_proto_http1.http1.start.Version.HTTP_11 100#u16 sl1 = ok (.Ok u, e, out1))
      (henc : fictionet_proto_http1.http1.encoder.Encoder.head kK e out1
        (fictionet_proto_http1.http1.send.SendContext.Response ctx)
        fictionet_proto_http1.http1.head.BodyKind.None = ok (.Ok 0#usize, e1, out2))
      (hs' : s' = { s with encoder := e1, rules := r, overrun := true })
  | sent
      (r : connection.Rules PENDING) (req : Exchange H) (date : Option (Array U8 29#usize))
      (sl sl1 out out1 out2 : Slice U8) (rc : ResponseContext)
      (ctx : fictionet_proto_http1.http1.send.ServerSendCtx)
      (head head2 : fictionet_core.byte_stream.octets.Short)
      (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (u : Unit) (length : Usize) (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hint : connection.Rules.interim_sent s.rules 100#u16 false = ok r)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hdate : rules.Http1.date aR aM cB hH kK cC { s with rules := r } = ok date)
      (hsl : lift (Array.to_slice (Std.Array.empty U8)) = ok sl)
      (hrc : rules.automatic_context = ok rc)
      (hctx : rules.response_context req.request sl rc date false exchange.received = ok ctx)
      (hhead : fictionet_core.byte_stream.octets.Short.new = ok head)
      (hroom : fictionet_core.byte_stream.octets.Short.room head = ok (out, room_back))
      (hsl1 : lift (Array.to_slice (Std.Array.empty U8)) = ok sl1)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        fictionet_proto_http1.http1.start.Version.HTTP_11 100#u16 sl1 = ok (.Ok u, e, out1))
      (henc : fictionet_proto_http1.http1.encoder.Encoder.head kK e out1
        (fictionet_proto_http1.http1.send.SendContext.Response ctx)
        fictionet_proto_http1.http1.head.BodyKind.None = ok (.Ok length, e1, out2))
      (hne : length ≠ 0#usize)
      (hkeep : fictionet_core.byte_stream.octets.Short.keep (room_back out2) length = ok head2)
      (hact : rules.Http1.active aR aM cB hH kK cC { s with encoder := e1, rules := r } = ok s1)
      (hsend : rules.Http1.send aR aM cB hH kK cC s1
        (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Short head2) false) = ok s')

/-- Exact two-way effect lemma for `rules.Http1.continue_now`. -/
theorem continue_now_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) :
    rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok s' ↔
    ContinueNowRun aR aM cB hH kK cC s s' exchange := by
  constructor
  · intro h
    unfold rules.Http1.continue_now at h
    ok_simp h
    obtain ⟨r, hint, h⟩ := h
    obtain ⟨o, hget, h⟩ := h
    cases o with
    | none => ok_simp h; exact .noExchange r hint hget h.symm
    | some req =>
      ok_simp h
      obtain ⟨date, hdate, h⟩ := h
      obtain ⟨sl, hsl, h⟩ := h
      obtain ⟨rc, hrc, h⟩ := h
      obtain ⟨ctx, hctx, h⟩ := h
      obtain ⟨head, hhead, h⟩ := h
      obtain ⟨out, h⟩ := h
      obtain ⟨rb, hroom, h⟩ := h
      obtain ⟨sl1, hsl1, h⟩ := h
      obtain ⟨r1, h⟩ := h
      obtain ⟨e, h⟩ := h
      obtain ⟨out1, hst, h⟩ := h
      cases r1 with
      | Err err =>
        ok_simp h
        exact .statusErr r req date sl sl1 out out1 rc ctx head rb err e
          hint hget hdate hsl hrc hctx hhead hroom hsl1 hst h.symm
      | Ok u =>
        ok_simp h
        obtain ⟨r2, h⟩ := h
        obtain ⟨e1, h⟩ := h
        obtain ⟨out2, henc, h⟩ := h
        cases r2 with
        | Err err =>
          ok_simp h
          exact .headErr r req date sl sl1 out out1 out2 rc ctx head rb u err e e1
            hint hget hdate hsl hrc hctx hhead hroom hsl1 hst henc h.symm
        | Ok len =>
          dsimp only at h
          by_cases hzero : len = 0#usize
          · simp only [hzero, ↓reduceIte, ok_eq_ok] at h; subst hzero
            exact .zeroLen r req date sl sl1 out out1 out2 rc ctx head rb u e e1
              hint hget hdate hsl hrc hctx hhead hroom hsl1 hst henc h.symm
          · simp only [hzero, ↓reduceIte] at h; ok_simp h
            obtain ⟨head2, hkeep, h⟩ := h
            obtain ⟨s1, hact, hsend⟩ := h
            exact .sent r req date sl sl1 out out1 out2 rc ctx head head2 rb u len e e1 s1
              hint hget hdate hsl hrc hctx hhead hroom hsl1 hst henc hzero hkeep hact hsend
  · intro h
    unfold rules.Http1.continue_now
    cases h with
    | noExchange r hint hget hs' => rw [hint]; simp [hget, hs']
    | statusErr r req date sl sl1 out out1 rc ctx head rb err e
        hint hget hdate hsl hrc hctx hhead hroom hsl1 hst hs' =>
      have heq : sl1 = sl := ok_eq_ok.mp (hsl1.symm.trans hsl); subst heq
      simp [hint, hget, hdate, hsl, hrc, hctx, hhead, hroom, hst, hs']
    | headErr r req date sl sl1 out out1 out2 rc ctx head rb u err e e1
        hint hget hdate hsl hrc hctx hhead hroom hsl1 hst henc hs' =>
      have heq : sl1 = sl := ok_eq_ok.mp (hsl1.symm.trans hsl); subst heq
      simp [hint, hget, hdate, hsl, hrc, hctx, hhead, hroom, hst, henc, hs']
    | zeroLen r req date sl sl1 out out1 out2 rc ctx head rb u e e1
        hint hget hdate hsl hrc hctx hhead hroom hsl1 hst henc hs' =>
      have heq : sl1 = sl := ok_eq_ok.mp (hsl1.symm.trans hsl); subst heq
      simp [hint, hget, hdate, hsl, hrc, hctx, hhead, hroom, hst, henc, hs']
    | sent r req date sl sl1 out out1 out2 rc ctx head head2 rb u len e e1 s1
        hint hget hdate hsl hrc hctx hhead hroom hsl1 hst henc hne hkeep hact hsend =>
      have heq : sl1 = sl := ok_eq_ok.mp (hsl1.symm.trans hsl); subst heq
      simp [hint, hget, hdate, hsl, hrc, hctx, hhead, hroom, hst, henc, hne, hkeep, hact, hsend]

theorem continue_now_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info)
    (h : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok s') :
    ∃ r, connection.Rules.interim_sent s.rules 100#u16 false = ok r ∧
      SameCore { s with rules := r } s' ∧ s'.user = s.user := by
  cases (continue_now_iff aR aM cB hH kK cC s s' exchange).mp h with
  | noExchange r hint _ hs' => subst hs'; exact ⟨r, hint, SameCore.of_rfl, rfl⟩
  | statusErr r _ _ _ _ _ _ _ _ _ _ _ _ hint _ _ _ _ _ _ _ _ _ hs' =>
    subst hs'; exact ⟨r, hint, SameCore.of_rfl, rfl⟩
  | headErr r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hint _ _ _ _ _ _ _ _ _ _ hs' =>
    subst hs'; exact ⟨r, hint, SameCore.of_rfl, rfl⟩
  | zeroLen r _ _ _ _ _ _ _ _ _ _ _ _ _ _ hint _ _ _ _ _ _ _ _ _ _ hs' =>
    subst hs'; exact ⟨r, hint, SameCore.of_rfl, rfl⟩
  | sent r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 s1 hint _ _ _ _ _ _ _ _ _ _ _ _ hact hsend =>
    obtain ⟨sc2, hu2⟩ := active_core aR aM cB hH kK cC { s with encoder := e1, rules := r } s1 hact
    obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC s1 _ s' hsend
    have sc12 : SameCore { s with rules := r } s1 :=
      { server := sc2.server, config := sc2.config, rules := sc2.rules, read := sc2.read,
        write := sc2.write, connection := sc2.connection, decoder := sc2.decoder,
        reading := sc2.reading, segment := sc2.segment, carry := sc2.carry,
        below := sc2.below, exchanges := sc2.exchanges, oldest := sc2.oldest, handoff := sc2.handoff }
    exact ⟨r, hint, sc12.trans sc3, hu3.trans hu2⟩

end ContinueNowEffect

end Http1EngineRuns
