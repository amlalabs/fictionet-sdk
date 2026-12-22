module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Core.Octets
import all FictionetEngineHttp1.Groups.rules_Http1_receive_data
@[expose] public section

/-! # Effect lemma for `rules.Http1.receive_data` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen octets_part usize_saturating_sub_val uadd_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ReceiveDataEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.receive_data`. -/
inductive ReceiveDataRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noCarry
      (hca : s.carry = none)
      (hres : res = (false, s))
  | discarded
      (span : fictionet_codec.parse.Span) (r1 : connection.Rules PENDING)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hca : s.carry = some span)
      (hr : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (hdis : rd.discard = true)
      (hact : rules.Http1.active aR aM cB hH kK cC { s with rules := r1, carry := none } = ok s1)
      (hres : res = (true, s1))
  | full
      (span : fictionet_codec.parse.Span) (r1 : connection.Rules PENDING)
      (hca : s.carry = some span)
      (hr : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (hdis : rd.discard = false)
      (hfull : s.user_octets ≥ s.config.user_octets)
      (hres : res = (false, { s with rules := r1 }))
  | noSegment
      (span : fictionet_codec.parse.Span) (r1 : connection.Rules PENDING)
      (space len count cut : Usize)
      (hca : s.carry = some span)
      (hr : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (hdis : rd.discard = false)
      (hnfull : ¬ (s.user_octets ≥ s.config.user_octets))
      (hspace : s.config.user_octets - s.user_octets = ok space)
      (hlen : lift (core.num.Usize.saturating_sub span.end span.start) = ok len)
      (hcount : count = if len < space then len else space)
      (hcut : span.start + count = ok cut)
      (hseg : s.segment = none)
      (hres : res = (false, { s with rules := r1, carry := none }))
  | delivered
      (span : fictionet_codec.parse.Span) (r1 : connection.Rules PENDING)
      (space len count cut : Usize) (held : Held B)
      (bytes : fictionet_core.byte_stream.octets.Octets B)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hca : s.carry = some span)
      (hr : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (hdis : rd.discard = false)
      (hnfull : ¬ (s.user_octets ≥ s.config.user_octets))
      (hspace : s.config.user_octets - s.user_octets = ok space)
      (hlen : lift (core.num.Usize.saturating_sub span.end span.start) = ok len)
      (hcount : count = if len < space then len else space)
      (hcut : span.start + count = ok cut)
      (hseg : s.segment = some held)
      (hbytes : fictionet_core.byte_stream.octets.Octets.part aR cB held.bytes span.start cut = ok bytes)
      (hact : rules.Http1.active aR aM cB hH kK cC
        { s with rules := r1, carry := if cut < span.end then some { span with start := cut } else none } = ok s1)
      (hemit : rules.Http1.emit aR aM cB hH kK cC s1 (Event.Content rd.number bytes) = ok s2)
      (hres : res = (true, s2))

/-- Exact two-way effect lemma for `rules.Http1.receive_data`. -/
theorem receive_data_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.receive_data aR aM cB hH kK cC s rd = ok res ↔
    ReceiveDataRun aR aM cB hH kK cC s rd res := by
  have hstep : ∀ (r1 : connection.Rules PENDING),
      (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1 →
      (if s.server = true then do let r0 ← connection.Rules.content s.rules rd.number; ok (r0, rd)
       else ok (s.rules, rd)) = ok (r1, rd) := by
    intro r1 hr
    cases hsrv : s.server <;> rw [hsrv] at hr
    · simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr ⊢; rw [hr]
    · simp only [↓reduceIte] at hr ⊢; rw [hr]; simp only [bind_ok]
  constructor
  · intro h
    unfold rules.Http1.receive_data at h
    cases hca : s.carry with
    | none => rw [hca] at h; ok_simp h; exact .noCarry hca h.symm
    | some span =>
      rw [hca] at h; dsimp only at h; ok_simp h
      obtain ⟨r1, h⟩ := h
      obtain ⟨rd1, hbr, h⟩ := h
      have hbr' : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1 ∧
          rd1 = rd := by
        cases hsrv : s.server <;> rw [hsrv] at hbr
        · simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hbr ⊢
          exact ⟨hbr.1, hbr.2.symm⟩
        · simp only [↓reduceIte] at hbr ⊢; ok_simp hbr
          obtain ⟨r0, hc, hp⟩ := hbr; simp only [Prod.mk.injEq] at hp
          exact ⟨hp.1 ▸ hc, hp.2.symm⟩
      obtain ⟨hr, hrd_eq⟩ := hbr'; subst rd1
      cases hdis : rd.discard with
      | true =>
        rw [hdis] at h; simp only [↓reduceIte] at h; ok_simp h
        obtain ⟨s1, hact, h⟩ := h
        exact .discarded span r1 s1 hca hr hdis hact h.symm
      | false =>
        rw [hdis] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfull : s.user_octets ≥ s.config.user_octets
        · simp only [hfull, ↓reduceIte] at h; ok_simp h
          exact .full span r1 hca hr hdis hfull (by rw [← hca] at h; exact h.symm)
        · simp only [hfull, ↓reduceIte] at h; ok_simp h
          obtain ⟨space, hspace, h⟩ := h
          obtain ⟨len, hlen, h⟩ := h
          obtain ⟨count, hcount, h⟩ := h
          obtain ⟨cut, hcut, h⟩ := h
          have hce : count = if len < space then len else space := by
            by_cases hlt : len < space <;> simp [hlt] at hcount ⊢ <;> exact hcount.symm
          cases hseg : s.segment with
          | none =>
            rw [hseg] at h; ok_simp h; rw [← hseg] at h
            exact .noSegment span r1 space len count cut hca hr hdis hfull hspace hlen hce hcut hseg h.symm
          | some held =>
            rw [hseg] at h; dsimp only at h; ok_simp h
            obtain ⟨bytes, hbytes, h⟩ := h
            obtain ⟨o, ho, h⟩ := h
            obtain ⟨s1, hact, h⟩ := h
            obtain ⟨s2, hemit, h⟩ := h
            have hoe : o = if cut < span.end then some { span with start := cut } else none := by
              by_cases hlt : cut < span.end <;> simp [hlt] at ho ⊢ <;> exact ho.symm
            subst hoe
            rw [← hseg] at hact
            exact .delivered span r1 space len count cut held bytes s1 s2 hca hr hdis hfull
              hspace hlen hce hcut hseg hbytes hact hemit h.symm
  · intro h
    unfold rules.Http1.receive_data
    cases h with
    | noCarry hca hres => simp [hca, hres]
    | discarded span r1 s1 hca hr hdis hact hres =>
      rw [hca]; dsimp only; rw [hstep r1 hr]; simp only [bind_ok, uncurry_apply_pair]
      simp only [hdis, ↓reduceIte]; rw [hact]; simp [hres]
    | full span r1 hca hr hdis hfull hres =>
      rw [hca]; dsimp only; rw [hstep r1 hr]; simp only [bind_ok, uncurry_apply_pair]
      have hs_eq : ({ s with rules := r1, carry := some span } : Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with rules := r1 } := by rw [← hca]
      simp only [hdis, Bool.false_eq_true, ↓reduceIte, hfull, hs_eq, hres]
    | noSegment span r1 space len count cut hca hr hdis hnfull hspace hlen hcount hcut hseg hres =>
      rw [hca]; dsimp only; rw [hstep r1 hr]; simp only [bind_ok, uncurry_apply_pair]
      simp only [hdis, Bool.false_eq_true, ↓reduceIte, hnfull]
      rw [hspace]; simp only [bind_ok]; rw [hlen]; simp only [bind_ok]
      have hcm : (if len < space then ok len else ok space) = ok count := by
        subst hcount; by_cases hlt : len < space <;> simp [hlt]
      have hs_eq : ({ s with rules := r1, segment := none, carry := none } : Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with rules := r1, carry := none } := by rw [← hseg]
      rw [hcm]; simp only [bind_ok]; rw [hcut]; simp only [bind_ok, hseg, hs_eq, hres]
    | delivered span r1 space len count cut held bytes s1 s2 hca hr hdis hnfull hspace hlen hcount
        hcut hseg hbytes hact hemit hres =>
      rw [hca]; dsimp only; rw [hstep r1 hr]; simp only [bind_ok, uncurry_apply_pair]
      simp only [hdis, Bool.false_eq_true, ↓reduceIte, hnfull]
      rw [hspace]; simp only [bind_ok]; rw [hlen]; simp only [bind_ok]
      have hcm : (if len < space then ok len else ok space) = ok count := by
        subst hcount; by_cases hlt : len < space <;> simp [hlt]
      have hs_eq : ({ s with rules := r1, segment := some held, carry := if cut < span.end then some { span with start := cut } else none } : Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with rules := r1, carry := if cut < span.end then some { span with start := cut } else none } := by rw [← hseg]
      rw [hcm]; simp only [bind_ok]; rw [hcut]; simp only [bind_ok, hseg]
      rw [hbytes]; simp only [bind_ok]
      have hom : (if cut < span.end then ok (some { span with start := cut }) else ok none) =
          ok (if cut < span.end then some { span with start := cut } else none) := by
        by_cases hlt : cut < span.end <;> simp [hlt]
      rw [hom]; simp only [bind_ok, hs_eq]; rw [hact]; simp only [bind_ok]; rw [hemit]; simp [hres]

/-- Pure delivery data when `receive_data` emits carried content. -/
structure ReceiveDataDeliver (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (sp : fictionet_codec.parse.Span) (r1 : connection.Rules PENDING) : Prop where
  not_discard : rd.discard = false
  carry_was : s.carry = some sp
  rules_step : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1
  core_no_carry : SameCore { s with rules := r1, carry := s'.carry } s'
  carry_sub : ∀ sp', s'.carry = some sp' → sp'.start.val ≤ sp'.«end».val ∧
    sp'.«end».val = sp.«end».val ∧ sp.start.val ≤ sp'.start.val
  user_cases :
    (s.user.len.val < USER.val ∧ ∃ bytes,
      Pushed s.user s'.user [Event.Content rd.number bytes] ∧
      (∀ held, s.segment = some held → sp.start.val ≤ sp.«end».val →
        sp.«end».val ≤ olen held.bytes →
        olen bytes + spanLen s'.carry = sp.«end».val - sp.start.val)) ∨
    (USER.val ≤ s.user.len.val ∧ Pushed s.user s'.user [])

/-- Unified pure outcome of `rules.Http1.receive_data`. -/
inductive ReceiveDataOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) : Prop where
  | noop (eq : s' = s)
  | rulesOnly (r1 : connection.Rules PENDING)
      (rules_step : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (eq : s' = { s with rules := r1 })
  | noSegment (sp : fictionet_codec.parse.Span) (carry_was : s.carry = some sp)
      (seg_none : s.segment = none) (r1 : connection.Rules PENDING)
      (rules_step : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (eq : s' = { s with rules := r1, segment := none, carry := none })
  | discarded (hd : rd.discard = true) (r1 : connection.Rules PENDING)
      (rules_step : (if s.server then connection.Rules.content s.rules rd.number else ok s.rules) = ok r1)
      (core : SameCore { s with rules := r1, carry := none } s')
      (user : s'.user = s.user)
  | delivered (sp : fictionet_codec.parse.Span) (r1 : connection.Rules PENDING)
      (h : ReceiveDataDeliver s s' rd sp r1)

theorem receive_data_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    ReceiveDataOutcome s s' rd := by
  cases (receive_data_iff aR aM cB hH kK cC s rd (b, s')).mp h with
  | noCarry _ hres =>
    simp only [Prod.mk.injEq] at hres; exact .noop hres.2
  | discarded _ r1 s1 _ hr hdis hact hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC { s with rules := r1, carry := none } s' hact
    exact .discarded hdis r1 hr sc hu
  | full _ r1 _ hr _ _ hres =>
    simp only [Prod.mk.injEq] at hres; exact .rulesOnly r1 hr hres.2
  | noSegment span r1 _ _ _ _ hca hr _ _ _ _ _ _ hseg hres =>
    simp only [Prod.mk.injEq] at hres
    exact .noSegment span hca hseg r1 hr (by rw [hres.2, ← hseg])
  | delivered span r1 space len count cut held bytes s1 s2 hca hr hdis _ _ hlen hcount hcut hseg
      hbytes hact hemit hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC _ s1 hact
    obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 (Event.Content rd.number bytes) s' hemit
    have sc12 := sc1.trans sc2
    have hcar : s'.carry = if cut < span.end then some { span with start := cut } else none := sc12.carry
    simp only [lift, ok_eq_ok] at hlen
    have hlenv : len.val = span.«end».val - span.start.val := by
      rw [← hlen]; exact usize_saturating_sub_val _ _
    have hcv : count.val ≤ len.val := by
      rw [hcount]; by_cases hlt : len < space
      · simp [hlt]
      · simp [hlt]; have := (UScalar.lt_equiv len space).not.mp hlt; omega
    have hcutv := uadd_ok hcut
    have hocar : (∀ sp', (if cut < span.end then some { span with start := cut } else none) = some sp' →
        sp'.start.val ≤ sp'.«end».val ∧ sp'.«end».val = span.«end».val ∧ span.start.val ≤ sp'.start.val) ∧
        (span.start.val ≤ span.«end».val →
          cut.val - span.start.val + spanLen (if cut < span.end then some { span with start := cut } else none) =
          span.«end».val - span.start.val) := by
      by_cases hlt : cut < span.«end»
      · have := (UScalar.lt_equiv _ _).mp hlt
        simp only [hlt, ↓reduceIte]
        refine ⟨fun sp' e => ?_, fun hse => ?_⟩
        · cases e; refine ⟨?_, rfl, ?_⟩ <;> simp only <;> omega
        · simp only [spanLen]; omega
      · have := (UScalar.lt_equiv _ _).not.mp hlt
        simp only [hlt, ↓reduceIte]
        exact ⟨fun sp' e => (by cases e), fun hse => by simp only [spanLen]; omega⟩
    refine .delivered span r1 {
      not_discard := hdis, carry_was := hca, rules_step := hr
      core_no_carry := {
        server := sc12.server, config := sc12.config, rules := sc12.rules
        read := sc12.read, write := sc12.write, connection := sc12.connection
        decoder := sc12.decoder, reading := sc12.reading, segment := sc12.segment
        carry := rfl, below := sc12.below, exchanges := sc12.exchanges
        oldest := sc12.oldest, handoff := sc12.handoff
      }
      carry_sub := fun sp' e => hocar.1 sp' (hcar ▸ e)
      user_cases := ?_
    }
    rcases hp2 with ⟨hlt, hp2⟩ | ⟨hge, hp2⟩
    · refine Or.inl ⟨hu1 ▸ hlt, bytes, hu1 ▸ hp2, fun held0 hseg0 hse hel => ?_⟩
      rw [hseg] at hseg0; cases hseg0
      have hbl := octets_part aR cB held.bytes span.start cut (by omega) (by omega) bytes hbytes
      rw [hbl, hcar]; exact hocar.2 hse
    · exact Or.inr ⟨hu1 ▸ hge, hu1 ▸ hp2⟩

/-- Outcome of `rules.Http1.receive_data` on a server state. -/
inductive ReceiveDataServerOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) : Prop where
  | noop (eq : s' = s)
  | content (r1 : connection.Rules PENDING)
      (hcont : connection.Rules.content s.rules rd.number = ok r1)
      (core : SameCore { s with rules := r1, carry := s'.carry } s')
      (user_push : ∃ es, Pushed s.user s'.user es ∧
        (es = [] ∨ ∃ bytes, es = [Event.Content rd.number bytes]))

theorem receive_data_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (rd : Receiving) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    ReceiveDataServerOutcome s s' rd := by
  cases receive_data_effect aR aM cB hH kK cC s s' rd b h with
  | noop eq => exact .noop eq
  | rulesOnly r1 hstep eq =>
    simp only [hsrv, ↓reduceIte] at hstep; subst eq
    exact .content r1 hstep (SameCore.refl _) ⟨[], Pushed.refl _, Or.inl rfl⟩
  | noSegment _ _ hseg r1 hstep eq =>
    simp only [hsrv, ↓reduceIte] at hstep; subst eq
    exact .content r1 hstep
      { server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl,
        connection := rfl, decoder := rfl, reading := rfl, segment := hseg.symm,
        carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl }
      ⟨[], Pushed.refl _, Or.inl rfl⟩
  | discarded _ r1 hstep sc hu =>
    simp only [hsrv, ↓reduceIte] at hstep
    exact .content r1 hstep
      { server := sc.server, config := sc.config, rules := sc.rules, read := sc.read,
        write := sc.write, connection := sc.connection, decoder := sc.decoder,
        reading := sc.reading, segment := sc.segment, carry := rfl, below := sc.below,
        exchanges := sc.exchanges, oldest := sc.oldest, handoff := sc.handoff }
      ⟨[], hu ▸ Pushed.refl _, Or.inl rfl⟩
  | delivered sp r1 hd =>
    have hstep := hd.rules_step; simp only [hsrv, ↓reduceIte] at hstep
    refine .content r1 hstep hd.core_no_carry ?_
    rcases hd.user_cases with ⟨-, bytes, hp, -⟩ | ⟨-, hp⟩
    · exact ⟨[Event.Content rd.number bytes], hp, Or.inr ⟨bytes, rfl⟩⟩
    · exact ⟨[], hp, Or.inl rfl⟩

/-- Effect lemma for `rules.Http1.receive_data` on a client state. -/
theorem receive_data_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (rd : Receiving) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    SameCore { s with carry := s'.carry } s' ∧ ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  cases receive_data_effect aR aM cB hH kK cC s s' rd b h with
  | noop eq => subst eq; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
  | rulesOnly r1 hstep eq =>
    simp only [hcl, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hstep; subst hstep; subst eq
    exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
  | noSegment _ _ hseg r1 hstep eq =>
    simp only [hcl, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hstep; subst hstep; subst eq
    exact ⟨{ server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl,
             connection := rfl, decoder := rfl, reading := rfl, segment := hseg.symm,
             carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl },
           [], Pushed.refl _, by simp⟩
  | discarded _ r1 hstep sc hu =>
    simp only [hcl, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hstep; subst hstep
    exact ⟨{ server := sc.server, config := sc.config, rules := sc.rules, read := sc.read,
             write := sc.write, connection := sc.connection, decoder := sc.decoder,
             reading := sc.reading, segment := sc.segment, carry := rfl, below := sc.below,
             exchanges := sc.exchanges, oldest := sc.oldest, handoff := sc.handoff },
           [], hu ▸ Pushed.refl _, by simp⟩
  | delivered sp r1 hd =>
    have hstep := hd.rules_step
    simp only [hcl, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hstep; subst hstep
    refine ⟨hd.core_no_carry, ?_⟩
    rcases hd.user_cases with ⟨-, bytes, hp, -⟩ | ⟨-, hp⟩
    · exact ⟨[Event.Content rd.number bytes], hp, by simp [NoRespEvt]⟩
    · exact ⟨[], hp, by simp⟩

end ReceiveDataEffect

end Http1EngineRuns
