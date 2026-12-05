import DnsEngine.Top.Resolver.Step
import DnsEngine.Effect.Config

/-! # The DNS resolver meets the RFCs over every run

`resolver_meets_rfc`: every run of the translated engine
(`engines/dns/src`) from `Dns::new`, on every configuration `new` accepts,
through any calls of `Dns::step` (every `Input`) and `Dns::take_reply`, shows
what `DnsResolverRun.RunOk` allows for the configuration's host
(`hostOf`: its excluded ports, its unicast addresses, its UDP offer): every
query it hands over has an ID and a UDP source port drawn from the entropy
inputs before it, a usable, non-excluded source port on one of the host's
addresses of the server's family, and is the standard query for a valid
name and no zone transfer, offering what the host can receive; no lookup
ends reporting an absence it never received.

It puts together `new_inv` (the constructor establishes `Inv`),
`step_contract` and `take_reply_inv` (every call keeps it and returns only
outputs `OutOk` allows), and `sent_ok` (an output `OutOk` allows, viewed as
an event, keeps `SentOk`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Usize}

/-! ## The constructor -/

/-- RFC 1122 3.2.1.3 through `Config.Valid`: every source `tables_valid`
accepts is on one of the host's unicast addresses. -/
theorem tables_valid_own (cfg : Config P X) (hv : Config.tables_valid cfg = ok true)
    (hs : cfg.source_count.val ≤ P.val) (hu : cfg.unicast_count.val ≤ P.val) :
    ∀ i (hi : i < P.val), i < cfg.source_count.val →
      (epOf (cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hi))).addr ∈ unicastOf cfg := by
  intro i hi hic
  unfold Config.tables_valid at hv
  ok_simp hv
  obtain ⟨b, -, hv⟩ := hv
  split at hv
  · simp at hv
  · ok_simp hv
    obtain ⟨b1, hb1, hv⟩ := hv
    split at hv
    · simp at hv
    · rename_i hb1f
      -- The unicast test of one endpoint.
      have hinner : ∀ x : Endpoint, ∃ r, table.any table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress
          cfg.unicast cfg.unicast_count x = ok r ∧ (r = true ↔ (epOf x).addr ∈ unicastOf cfg) := by
        intro x
        obtain ⟨r, hr, hiff⟩ := DnsEngineConfig.table_any_loop_spec
          table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress cfg.unicast cfg.unicast_count x
          (fun a => addrOf a = (epOf x).addr)
          (fun a => by
            obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
              { Endpoint.ZERO with addr := a.addr, wide := a.wide } x
            exact ⟨r, hr, hiff⟩) hu cfg.unicast_count.val 0#usize (by simp)
        refine ⟨r, hr, hiff.trans ⟨?_, ?_⟩⟩
        · rintro ⟨j, hj, -, ⟨hjc, he⟩⟩
          unfold unicastOf
          rw [List.mem_map]
          refine ⟨cfg.unicast.val[j]'(by rw [cfg.unicast.property]; exact hj), ?_, he⟩
          exact List.mem_iff_getElem.mpr ⟨j, by simp [cfg.unicast.property]; omega,
            by simp [List.getElem_take]⟩
        · intro hm
          unfold unicastOf at hm
          rw [List.mem_map] at hm
          obtain ⟨a, ha, he⟩ := hm
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
          simp only [List.length_take, cfg.unicast.property] at hj
          refine ⟨j, by omega, Nat.zero_le _, ⟨by omega, ?_⟩⟩
          simp only [List.getElem_take] at hget
          rw [hget]; exact he
      -- The foreign test the code builds: the unicast addresses and their count.
      obtain ⟨f, hbf, hfu, hfc⟩ : ∃ f : table.Foreign P,
          table.any (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint P) cfg.sources
            cfg.source_count f = ok b1 ∧ f.unicast = cfg.unicast ∧ f.count = cfg.unicast_count :=
        ⟨_, hb1, rfl, rfl⟩
      obtain ⟨r, hr, hiff⟩ := DnsEngineConfig.table_any_loop_spec
        (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint P) cfg.sources cfg.source_count
        f (fun x => (epOf x).addr ∉ unicastOf cfg)
        (fun x => by
          obtain ⟨r, hr, hiff⟩ := hinner x
          refine ⟨!r, ?_, ?_⟩
          · simp only [table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint,
              table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test]
            rw [hfu, hfc, hr]; cases r <;> simp
          · cases r <;> simp_all) hs cfg.source_count.val 0#usize (by simp)
      have hb : b1 = r := by
        unfold table.any at hbf; rw [hbf] at hr; exact (ok_eq_ok.mp hr).symm ▸ rfl
      subst hb
      have hfalse : b1 = false := by simpa using hb1f
      by_contra hn
      exact absurd (hiff.mpr ⟨i, hi, Nat.zero_le _, ⟨hic, hn⟩⟩) (by rw [hfalse]; decide)

theorem empty_row (cfg : Config P X) (p : Pending S A)
    (h : lookup.empty S A = ok p) : RowOk cfg p := by
  unfold lookup.empty at h
  rw [ok_eq_ok] at h
  subst h
  refine {
    current := rfl,
    name_ok := nameOk_root,
    not_axfr := (by simp),
    udp_size_le := (by simp),
    count_ok := ⟨by simp, fun j => ⟨⟨?_, ?_⟩, fun hj => ⟨?_, ?_⟩⟩⟩ }
  all_goals simp [recordOf, sendsIn]

/-- `Dns::new` establishes the invariant, with no draws yet. -/
theorem new_inv (cfg : Config P X) (s0 : Dns L S A C Q P X)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) : Inv cfg [] s0 := by
  have h512 := (DnsEngineConfig.new_config_rfc cfg s0 hnew).2.2.1
  have hnone : ∀ {α : Type} {x : α}, (ok (none : Option α) : Result _) ≠ ok (some x) :=
    fun h => by rw [ok_eq_ok] at h; cases h
  unfold Dns.new at hnew
  simp only [lift, bind_ok] at hnew
  by_cases h1 : ((decide (cfg.work_limit = 0#u32) || decide (cfg.max_retained = 0#u64)) ||
      decide (cfg.udp_receive < 512#u16)) = true
  · simp only [h1, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h2 : (decide (cfg.max_lookups = 0#u32) ||
      decide (UScalar.cast .U64 cfg.max_lookups > UScalar.cast .U64 L)) = true
  · simp only [h2, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h3 : (decide (cfg.max_retained > UScalar.cast .U64 C) ||
      decide (cfg.max_retained > UScalar.cast .U64 Q)) = true
  · simp only [h3, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h4 : (decide (S > 64#usize) ||
      decide (UScalar.cast .U64 cfg.work_limit > UScalar.cast .U64 A)) = true
  · simp only [h4, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hnew
  have hdims : S.val ≤ 64 ∧ cfg.work_limit.val ≤ A.val := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h4
    obtain ⟨ha, hb⟩ := h4
    constructor <;> scalar_tac
  by_cases hmin : (decide (cfg.udp_minimum < 2000#u32) ||
      decide (cfg.udp_minimum > 5000#u32)) = true
  · simp only [hmin, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hmin, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hnh : (decide (cfg.no_history < 5000#u32) ||
      decide (cfg.no_history > 10000#u32)) = true
  · simp only [hnh, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hnh, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hret : ((decide (cfg.retry_limit = 0#u32) || decide (cfg.tcp_wait = 0#u64)) ||
      decide (cfg.tcp_wait >= CLOCK_LIMIT)) = true
  · simp only [hret, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hret, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hsc : (decide (cfg.source_count > P) || decide (cfg.excluded_count > X)) = true
  · simp only [hsc, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsc
  have hsc_le : cfg.source_count.val ≤ P.val := by scalar_tac
  have hxc : cfg.excluded_count.val ≤ X.val := by scalar_tac
  by_cases hhp : (decide (UScalar.cast .U64 L >= HIGH_PORTS) ||
      decide (UScalar.cast .U64 cfg.excluded_count >= HIGH_PORTS)) = true
  · simp only [hhp, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hhp, Bool.false_eq_true, ↓reduceIte] at hnew
  obtain ⟨inf, -, hnew⟩ := DnsResolverInv.bind_eq_ok.mp hnew
  obtain ⟨tot, -, hnew⟩ := DnsResolverInv.bind_eq_ok.mp hnew
  by_cases hhp2 : tot >= HIGH_PORTS
  · simp only [hhp2, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hhp2, ↓reduceIte] at hnew
  by_cases hlc : cfg.unicast_count > P
  · simp only [hlc, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hlc, ↓reduceIte] at hnew
  have huc : cfg.unicast_count.val ≤ P.val := by scalar_tac
  obtain ⟨tv, htv, hnew⟩ := DnsResolverInv.bind_eq_ok.mp hnew
  cases tv with
  | false => exact absurd hnew hnone
  | true =>
    simp only [↓reduceIte] at hnew
    ok_simp hnew
    obtain ⟨q, hq, p, _hr1⟩ := hnew; obtain ⟨hp, sl, hsl, _hr2⟩ := _hr1; obtain ⟨sl1, -, hnew⟩ := _hr2
    simp only [Option.some.injEq] at hnew
    subst hnew
    obtain ⟨q0, hq0, hh⟩ := QueueProofs.new_spec Queued Q
    rw [hq0, ok_eq_ok] at hq
    subst hq
    unfold slots.Slots.new at hsl
    ok_simp hsl
    obtain ⟨a1, -, rfl⟩ := hsl
    refine Inv.ofFields fun f => ?_
    cases f with
    | config => rfl
    | cfgOk =>
      exact {
        receive := h512,
        excluded := hxc,
        sources := hsc_le,
        unicast := huc,
        own := tables_valid_own cfg htv hsc_le huc }
    | queue => exact ⟨[], hh, by simp⟩
    | rows =>
      intro i hi
      simp only [Array.repeat_val, List.getElem_replicate]
      exact empty_row cfg p hp
    | draw => intro _ _ hd; cases hd
    | dims => exact hdims

/-! ## Runs and what they show -/

/-- One call a run makes: `Dns::step` with an input, `Dns::take_reply` with
any position, route and reply, or a reply handed in the way the stack hands
one in (`reply`): `Dns::reply_lookup` finds the lookup the reply answers, and
`Dns::take_reply` takes it up at that position when there is one. -/
inductive Call (S : Usize) (B : Type) (R : Usize) where
  | step (input : Input S)
  | take (at_ : Usize) (route : Route) (msg : message.Message B R)
  | reply (route : Route) (msg : message.Message B R)

/-- What a call returned. -/
inductive Returned where
  | stepped (out : Option Output)
  | taken (t : reply.Taken)
  | replied (at_ : Usize) (t : Option reply.Taken)

/-- The call `c` from `s` returned `a` and left `s'`. -/
def Called (inst : message.Octets B) (s : Dns L S A C Q P X)
    (c : Call S B R) (a : Returned) (s' : Dns L S A C Q P X) : Prop :=
  match c, a with
  | .step input, .stepped out => Dns.step s input = ok (out, s')
  | .take at_ route msg, .taken t => reply.Dns.take_reply inst s at_ route msg = ok (t, s')
  | .reply route msg, .replied at_ t =>
    reply.Dns.reply_lookup inst s route msg = ok at_ ∧
      (at_.val < s.lookups.count.val →
        ∃ t', t = some t' ∧ reply.Dns.take_reply inst s at_ route msg = ok (t', s')) ∧
      (¬ at_.val < s.lookups.count.val → t = none ∧ s' = s)
  | _, _ => False

/-- What a failure tells the client: no data and no name are absences, the
rest temporary failures. -/
def resultOf : Failure → Dns.Resolver.Result
  | .NoData => .dataNotFound
  | .NameError => .nameError
  | _ => .temporaryFailure

/-- A query as the run shows it. -/
def sentOf (route : Route) (id : U16) (question : Question) (opt : Option U16) :
    DnsResolverRun.Sent :=
  {
    udp := (match route with
    | .Udp loc rem => some (epOf loc, epOf rem)
    | .Tcp _ => none),
    id := id,
    qname := DnsQueryWire.nameOf question,
    qtype := question.qtype,
    qclass := question.qclass,
    payload := opt }

/-- An output as the run shows it. -/
def eventOf : Output → DnsResolverRun.Event
  | .Query _ route id question opt => .sent (sentOf route id question opt)
  | .Failed _ why => .failed (resultOf why)
  | .Connect _ _ => .other
  | .Close _ => .other

/-- What one call shows: the draw an entropy input hands over, or the output
a call returned. -/
def eventsOf : Call S B R → Returned → List DnsResolverRun.Event
  | .step (.Entropy id port), _ => [.draw id port]
  | .step _, .stepped (some o) => [eventOf o]
  | _, _ => []

/-- The draws the first `n` calls handed over. -/
def drawsUpTo (call : Nat → Call S B R) (n : Nat) : List (U16 × U16) :=
  (List.range n).flatMap fun i =>
    match call i with
    | .step input => drawsOf input
    | .take _ _ _ => []
    | .reply _ _ => []

/-- What the first `n` calls showed, in order. -/
def traceOf (call : Nat → Call S B R) (ans : Nat → Returned) (n : Nat) :
    List DnsResolverRun.Event :=
  (List.range n).flatMap fun i => eventsOf (call i) (ans i)

/-! ## From outputs to events -/

theorem sent_ok {cfg : Config P X} (hc : CfgOk cfg) {d : List (U16 × U16)}
    {before : List DnsResolverRun.Event}
    (hd : ∀ id port, (id, port) ∈ d → DnsResolverRun.Event.draw id port ∈ before)
    (route : Route) (id : U16) (question : Question) (opt : Option U16)
    (hq : QueryOk cfg d route id question opt) :
    DnsResolverRun.SentOk (hostOf cfg) before (sentOf route id question opt) := by
  obtain ⟨port, hp, hport⟩ := hq.drawn
  have hname := hq.name_ok
  have hqt := hq.not_axfr
  have hopt := hq.opt_le
  have hudp := hq.udp_route
  refine ⟨⟨port, hd _ _ hp, fun src dst he => ?_⟩, fun src dst he => ?_, ?_⟩
  · cases route with
    | Udp loc rem =>
      simp only [sentOf, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [← hport loc rem rfl]; rfl
    | Tcp _ => simp [sentOf] at he
  · cases route with
    | Udp loc rem =>
      simp only [sentOf, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hudp loc rem rfl
    | Tcp _ => simp [sentOf] at he
  · obtain ⟨n, hqm⟩ := DnsResolverRun.query_message_ok id question hname opt hqt cfg.udp_receive.val
      (fun sz h => ⟨hc.receive, hopt sz h⟩) _
    exact ⟨n, hqm.valid, hqm.flat, ⟨hqm.sender_rules, hqm.encodes, ⟨hqm.udp_fits, hqm.axfr_ok, hqm.payload_ok⟩⟩⟩

theorem failed_ok (why : Failure) (h : why ≠ .NoData ∧ why ≠ .NameError) :
    Dns.Resolver.TemporaryFailureNotAbsence none (resultOf why) := by
  intro _
  cases why <;> simp_all [resultOf]

/-! ## The whole run -/

theorem drawsUpTo_succ (call : Nat → Call S B R) (n : Nat) :
    drawsUpTo call (n + 1) = drawsUpTo call n ++
      (match call n with
       | .step input => drawsOf input
       | .take _ _ _ => []
       | .reply _ _ => []) := by
  simp [drawsUpTo, List.range_succ, List.flatMap_append]

theorem traceOf_succ (call : Nat → Call S B R) (ans : Nat → Returned) (n : Nat) :
    traceOf call ans (n + 1) = traceOf call ans n ++ eventsOf (call n) (ans n) := by
  simp [traceOf, List.range_succ, List.flatMap_append]

theorem draws_in_trace (call : Nat → Call S B R) (ans : Nat → Returned) :
    ∀ n id port, (id, port) ∈ drawsUpTo call n →
      DnsResolverRun.Event.draw id port ∈ traceOf call ans n := by
  intro n
  induction n with
  | zero => intro id port h; simp [drawsUpTo] at h
  | succ n ih =>
    intro id port h
    rw [drawsUpTo_succ] at h
    rw [traceOf_succ]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (ih id port h)
    · apply List.mem_append_right
      cases hc : call n with
      | step input =>
        rw [hc] at h
        cases input <;> simp [drawsOf] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [eventsOf]
      | take _ _ _ => rw [hc] at h; cases h
      | reply _ _ => rw [hc] at h; cases h

/-- Appending events that keep the rules, against everything before them,
keeps `RunOk`. -/
theorem runOk_append {h : DnsResolverRun.Host} {tr new : List DnsResolverRun.Event}
    (hr : DnsResolverRun.RunOk h tr)
    (hnew : ∀ k e, new[k]? = some e →
      (∀ s, e = .sent s → DnsResolverRun.SentOk h (tr ++ new.take k) s) ∧
      (∀ r, e = .failed r → Dns.Resolver.TemporaryFailureNotAbsence none r)) :
    DnsResolverRun.RunOk h (tr ++ new) := by
  obtain ⟨hs, hf⟩ := hr
  refine ⟨fun i s he => ?_, fun i r he => ?_⟩
  · by_cases hi : i < tr.length
    · rw [List.getElem?_append_left hi] at he
      rw [List.take_append_of_le_length (by omega)]
      exact hs i s he
    · rw [List.getElem?_append_right (by omega)] at he
      have := (hnew _ _ he).1 s rfl
      rw [List.take_append, List.take_of_length_le (by omega)]
      simpa [show tr.length + (i - tr.length) = i by omega] using this
  · by_cases hi : i < tr.length
    · rw [List.getElem?_append_left hi] at he
      exact hf i r he
    · rw [List.getElem?_append_right (by omega)] at he
      exact (hnew _ _ he).2 r rfl

/-- What the first `n` calls keep: the invariant with their draws, and a run
`RunOk` allows. -/
theorem prefix_ok (inst : message.Octets B)
    (cfg : Config P X) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R)
    (ans : Nat → Returned) (h0 : Inv cfg [] (st 0)) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    Inv cfg (drawsUpTo call n) (st n) ∧ DnsResolverRun.RunOk (hostOf cfg) (traceOf call ans n) := by
  induction n with
  | zero =>
    refine ⟨by simpa [drawsUpTo] using h0, fun i s h => by simp [traceOf] at h,
      fun i r h => by simp [traceOf] at h⟩
  | succ n ih =>
    obtain ⟨hinv, hrun⟩ := ih (fun i hi => hcalls i (by omega))
    have hcall := hcalls n (by omega)
    have hd := draws_in_trace call ans n
    rw [drawsUpTo_succ, traceOf_succ]
    unfold Called at hcall
    cases hc : call n with
    | step input =>
      rw [hc] at hcall
      cases ha : ans n with
      | taken _ => rw [ha] at hcall; cases hcall
      | replied _ _ => rw [ha] at hcall; cases hcall
      | stepped out =>
        rw [ha] at hcall
        obtain ⟨hinv', hout⟩ := step_contract (st n) input hinv _ hcall
        refine ⟨hinv', runOk_append hrun ?_⟩
        intro k e he
        cases input with
        | Entropy id port =>
          simp only [eventsOf] at he
          have he' : e = .draw id port := by
            match k, he with
            | 0, he => simpa using he.symm
          subst he'
          exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        | _ =>
          cases out with
          | none => simp [eventsOf] at he
          | some o =>
            simp only [eventsOf] at he
            have he' : k = 0 ∧ e = eventOf o := by
              match k, he with
              | 0, he => exact ⟨rfl, by simpa using he.symm⟩
            obtain ⟨rfl, rfl⟩ := he'
            simp only [List.take_zero, List.append_nil]
            have ho := hout o rfl
            refine ⟨fun s hs => ?_, fun r hr => ?_⟩
            · cases o with
              | Query _ route id question opt =>
                simp only [eventOf, DnsResolverRun.Event.sent.injEq] at hs
                subst hs
                simpa using sent_ok hinv.cfgOk (fun id port hm => hd id port hm) route id
                  question opt ho
              | _ => simp [eventOf] at hs
            · cases o with
              | Failed _ why =>
                simp only [eventOf, DnsResolverRun.Event.failed.injEq] at hr
                subst hr
                exact failed_ok why ho
              | _ => simp [eventOf] at hr
    | take at_ route msg =>
      rw [hc] at hcall
      cases ha : ans n with
      | stepped _ => rw [ha] at hcall; cases hcall
      | taken t =>
        rw [ha] at hcall
        refine ⟨by rw [List.append_nil]; exact take_reply_inv inst (st n) at_ route msg hinv _ hcall,
          by simpa [eventsOf] using hrun⟩
      | replied _ _ => rw [ha] at hcall; cases hcall
    | reply route msg =>
      rw [hc] at hcall
      cases ha : ans n with
      | stepped _ => rw [ha] at hcall; cases hcall
      | taken _ => rw [ha] at hcall; cases hcall
      | replied at_ t =>
        rw [ha] at hcall
        obtain ⟨-, htake, hnone⟩ := hcall
        refine ⟨?_, by simpa [eventsOf] using hrun⟩
        rw [List.append_nil]
        by_cases hat : at_.val < (st n).lookups.count.val
        · obtain ⟨t', -, ht'⟩ := htake hat
          exact take_reply_inv inst (st n) at_ route msg hinv _ ht'
        · rw [(hnone hat).2]; exact hinv

/-- The top theorem: every run of the translated DNS resolver from
`Dns::new`, through any calls of `Dns::step` and `Dns::take_reply`, shows what
`DnsResolverRun.RunOk` allows for its host (RFC 1034 5.2.3; RFC 1035 2.3.4,
3.1, 4.1, 4.1.1, 4.2.1; RFC 1122 3.2.1.3; RFC 5452 9.2; RFC 6891 6.1.2,
6.2.3). -/
theorem resolver_meets_rfc (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (n : Nat) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    DnsResolverRun.RunOk (hostOf cfg) (traceOf call ans n) :=
  (prefix_ok inst cfg st call ans (hst ▸ new_inv cfg s0 hnew) n hcalls).2

#print axioms resolver_meets_rfc

end DnsResolverInv
