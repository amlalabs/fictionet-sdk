import DhcpEngineServerTimerPick
import DhcpEncodeComplete
import DhcpEngineServerFit
import DhcpEngineServerWant

section

/-! # The parameters of an offer or acknowledgement (`ServerParamsMust`)

`params_must`: a DHCPOFFER or DHCPACK to a DHCPREQUEST meets
`ServerParamsMust` when it carries, for every configuration code other than
the timers, exactly the value the rules choose, and carries the timers
`choose_timers` picked: no other reply that meets the other server rules
carries more of the chosen values the client requested, nor as many and
more chosen values in all, since carrying a timer is ranked so
(`rankN`) and every other chosen value is already carried. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose
  DhcpServerLease

namespace DhcpServerGrantParams

/-! ## Counting chosen values -/

/-- The timer codes. -/
def isT (c : UInt8) : Bool := c == 58 || c == 59

theorem len_split (cs : List UInt8) (f : UInt8 → Bool) :
    (cs.filter f).length =
      (cs.filter (fun c => !isT c && f c)).length + (cs.filter (fun c => isT c && f c)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filter_cons]
    cases isT c <;> cases f c <;>
      simp only [Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem len_mono (cs : List UInt8) (f g : UInt8 → Bool) (h : ∀ c, f c = true → g c = true) :
    (cs.filter f).length ≤ (cs.filter g).length :=
  (List.monotone_filter_right cs h).length_le

theorem timer_codes : Dhcp.allCodes.filter isT = [58, 59] := by decide

theorem timers_count (g f : UInt8 → Bool) :
    ((Dhcp.allCodes.filter g).filter (fun c => isT c && f c)).length =
      (if (g 58 && f 58) = true then 1 else 0) + (if (g 59 && f 59) = true then 1 else 0) := by
  rw [List.filter_filter]
  have : (fun c => isT c && f c && g c) = (fun c => g c && f c && isT c) := by
    funext c; cases g c <;> cases isT c <;> cases f c <;> rfl
  have e : Dhcp.allCodes.filter (fun c => g c && f c && isT c) =
      ([58, 59] : List UInt8).filter (fun c => g c && f c) := by
    rw [← timer_codes, List.filter_filter]
  rw [this, e]
  simp only [List.filter_cons, List.filter_nil]
  cases g 58 <;> cases f 58 <;> cases g 59 <;> cases f 59 <;> rfl

/-- A conforming message's timers are four octets. -/
theorem conf_timer (b : Dhcp.Bytes) (mm : Dhcp.Message) (h : Dhcp.Conforms b mm) (c : UInt8)
    (hc : c = 58 ∨ c = 59) (v : Dhcp.Bytes) (hv : mm.opts c = some v) : v.length = 4 := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ :=
    DhcpEncode.conforms_extract b mm h
  have hmem : c ∈ Dhcp.allCodes := by rcases hc with rfl | rfl <;> decide
  have hkind : Dhcp.kindOf c = some .duration := by rcases hc with rfl | rfl <;> rfl
  have := hk c hmem v .duration hv hkind
  by_contra hne
  simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hne] at this

/-! ## Ranks -/

/-- A chosen timer's share of the rank, the selected requested part. -/
def rq (c s q : Bool) : Nat := if (c && s && q) = true then 1 else 0

/-- A chosen timer's share of the rank, the selected unrequested part. -/
def ru (c s q : Bool) : Nat := if (c && s && !q) = true then 1 else 0

def kk (c : Bool) : Nat := if c = true then 1 else 0

theorem rank_eq (a b : server.select.Timer) (x y : Bool) :
    rankN a b x y = 100 * (rq x a.selected a.requested + rq y b.selected b.requested) +
      10 * (ru x a.selected a.requested + ru y b.selected b.requested) + kk x + kk y := by
  unfold rankN rq ru kk
  cases x <;> cases y <;> cases a.selected <;> cases a.requested <;> cases b.selected <;>
    cases b.requested <;> rfl

theorem share_le (c s q : Bool) : rq c s q + ru c s q ≤ 1 := by
  unfold rq ru; cases c <;> cases s <;> cases q <;> decide

theorem kk_le (c : Bool) : kk c ≤ 1 := by unfold kk; cases c <;> decide

/-- Ranks order the timers' shares as `ServerParamsMust` orders counts. -/
theorem rank_order (ra ua rb ub ka kb ra' ua' rb' ub' ka' kb' : Nat)
    (h1 : ra + ua ≤ 1) (h2 : rb + ub ≤ 1) (h3 : ka ≤ 1) (h4 : kb ≤ 1)
    (h3' : ka' ≤ 1) (h4' : kb' ≤ 1)
    (h : 100 * (ra' + rb') + 10 * (ua' + ub') + ka' + kb' ≤
      100 * (ra + rb) + 10 * (ua + ub) + ka + kb) :
    ra' + rb' ≤ ra + rb ∧ (ra' + rb' = ra + rb → ua' + ub' ≤ ua + ub) := by
  omega

theorem timers_all (f : UInt8 → Bool) :
    (Dhcp.allCodes.filter (fun c => isT c && f c)).length =
      (if f 58 = true then 1 else 0) + (if f 59 = true then 1 else 0) := by
  have : (fun c => isT c && f c) = (fun c => f c && isT c) := by
    funext c; cases isT c <;> cases f c <;> rfl
  rw [this, ← List.filter_filter, timer_codes]
  simp only [List.filter_cons, List.filter_nil]
  cases f 58 <;> cases f 59 <;> rfl

theorem rq_req (c s q : Bool) : (if (q && (c && s)) = true then 1 else 0) = rq c s q := by
  unfold rq; cases c <;> cases s <;> cases q <;> rfl

theorem rq_all (c s q : Bool) : (if (c && s) = true then 1 else 0) = rq c s q + ru c s q := by
  unfold rq ru; cases c <;> cases s <;> cases q <;> rfl

/-! ## Timers carried -/

/-- What `carried` counts at a code. -/
def carries (want : UInt8 → Option Dhcp.Bytes) (x : Dhcp.Message) (c : UInt8) : Bool :=
  (want c).isSome && x.opts c == want c

theorem pickT_some {c : Bool} {v : Option Duration} {d : Duration} (h : pickT c v = some d) :
    c = true ∧ v = some d := by
  cases c
  · simp [pickT] at h
  · exact ⟨rfl, h⟩

/-- The reply carries a timer's chosen value exactly when it carries the
timer and a rule selected it. -/
theorem timer_carries (want : UInt8 → Option Dhcp.Bytes) (mm : Dhcp.Message) (code : UInt8)
    (c : Bool) (a : server.select.Timer) (t : Option Duration) (q : Bool)
    (hta : TimerOk (want code) q t a) (h : mm.opts code = (pickT c a.value).map durBytes) :
    carries want mm code = (c && a.selected) := by
  unfold carries
  cases hs : a.selected
  · have hu := hta.unsel hs
    cases hw : want code with
    | none => simp
    | some v =>
      rw [hw] at hu
      simp only [Option.isSome_some, ↓reduceIte] at hu
      rw [h, hu]
      cases c <;> simp [pickT]
  · obtain ⟨d, hv, hw⟩ := hta.sel hs
    rw [h, hv, hw]
    cases c <;> simp [pickT]

/-- A timer another reply carries is the candidate's value, and it counts
exactly when a rule selected it. -/
theorem timer_alt (want : UInt8 → Option Dhcp.Bytes) (mm m' : Dhcp.Message) (code : UInt8)
    (c : Bool) (a : server.select.Timer) (t : Option Duration) (q : Bool)
    (hta : TimerOk (want code) q t a) (h : mm.opts code = (pickT c a.value).map durBytes)
    (hconf : ∀ v, m'.opts code = some v → v.length = 4)
    (hsel : (want code).isSome = true → m'.opts code = want code ∨ m'.opts code = none)
    (hns : (want code).isSome = false → m'.opts code = mm.opts code ∨ m'.opts code = none) :
    (∀ x, m'.opts code = some x → ∃ d, a.value = some d ∧ x = durBytes d) ∧
      carries want m' code = ((m'.opts code).isSome && a.selected) := by
  have part : ∀ x, m'.opts code = some x → ∃ d, a.value = some d ∧ x = durBytes d := by
    intro x hx
    cases hw : want code with
    | none =>
      rcases hns (by simp [hw]) with ho | ho
      · rw [hx, h] at ho
        cases hp : pickT c a.value with
        | none => rw [hp] at ho; cases ho
        | some d =>
          rw [hp, Option.map_some, Option.some.injEq] at ho
          exact ⟨d, (pickT_some hp).2, ho⟩
      · rw [hx] at ho; cases ho
    | some v =>
      rcases hsel (by simp [hw]) with ho | ho
      · rw [hx, hw, Option.some.injEq] at ho
        subst ho
        have hs := hta.sel_of x hw (hconf x hx)
        obtain ⟨d, hv, hwd⟩ := hta.sel hs
        rw [hw, Option.some.injEq] at hwd
        exact ⟨d, hv, hwd⟩
      · rw [hx] at ho; cases ho
  refine ⟨part, ?_⟩
  unfold carries
  cases ho : m'.opts code with
  | none => cases want code <;> simp
  | some x =>
    obtain ⟨d, hv, hx⟩ := part x ho
    cases hs : a.selected
    · have hu := hta.unsel hs
      cases hw : want code with
      | none => simp
      | some v =>
        rw [hw] at hu
        simp only [Option.isSome_some, ↓reduceIte] at hu
        rw [hu] at hv; cases hv
    · obtain ⟨d', hv', hwd⟩ := hta.sel hs
      rw [hv, Option.some.injEq] at hv'
      subst hv'
      rw [hwd, hx]
      simp

/-- The duration another reply's timer means. -/
theorem dur_alt (m' : Dhcp.Message) (code : UInt8) (a : server.select.Timer)
    (hk : Dhcp.kindOf code = some .duration) (hwire : WireOpt a.value)
    (h : ∀ x, m'.opts code = some x → ∃ d, a.value = some d ∧ x = durBytes d) :
    m'.durationOpt code = (pickT (m'.opts code).isSome a.value).map durOf := by
  cases ho : m'.opts code with
  | none => simp [pickT, durOpt_none m' code ho]
  | some x =>
    obtain ⟨d, hv, hx⟩ := h x ho
    rw [hx] at ho
    rw [durOpt_of m' code d hk ho (hwire d hv)]
    simp [pickT, hv]

theorem rule51 (s : Dhcp.ServerSend) (hs : (∃ q, s = .offer q) ∨ (∃ q, s = .ackRequest q)) :
    Dhcp.serverOptionRule s 51 = .must := by
  rcases hs with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> rfl

theorem cfg58 : Dhcp.isConfigParam 58 = true := by decide
theorem cfg59 : Dhcp.isConfigParam 59 = true := by decide
theorem cfg51 : Dhcp.isConfigParam 51 = false := by decide

end DhcpServerGrantParams

end

section

/-! # `ServerParamsMust` of an offer or acknowledgement

`params_must`: a DHCPOFFER or a DHCPACK to a DHCPREQUEST that carries, for
every configuration code other than T1 and T2, exactly the value the rules
choose (`want`), and carries the timers `choose_timers` picked from
`select::timer`'s candidates, meets `ServerParamsMust`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose
  DhcpServerLease DhcpServerGrantParams

namespace DhcpServerGrantMax

/-- The counts `ServerParamsMust` compares, split into the codes other
than the timers and the two timers. -/
theorem carried_split (want : UInt8 → Option Dhcp.Bytes) (x : Dhcp.Message) (g : UInt8 → Bool) :
    Dhcp.carried want x (Dhcp.allCodes.filter g) =
      ((Dhcp.allCodes.filter g).filter (fun c => !isT c && carries want x c)).length +
        (if (g 58 && carries want x 58) = true then 1 else 0) +
        (if (g 59 && carries want x 59) = true then 1 else 0) := by
  unfold Dhcp.carried
  rw [show (fun c => (want c).isSome && x.opts c == want c) = carries want x from rfl,
    len_split, timers_count, Nat.add_assoc]

theorem carried_split_all (want : UInt8 → Option Dhcp.Bytes) (x : Dhcp.Message) :
    Dhcp.carried want x Dhcp.allCodes =
      (Dhcp.allCodes.filter (fun c => !isT c && carries want x c)).length +
        (if carries want x 58 = true then 1 else 0) +
        (if carries want x 59 = true then 1 else 0) := by
  unfold Dhcp.carried
  rw [show (fun c => (want c).isSome && x.opts c == want c) = carries want x from rfl,
    len_split, timers_all, Nat.add_assoc]

/-- `ServerParamsMust` of an offer or acknowledgement. -/
theorem params_must (self : Dhcp.IPv4 → Prop) (want : UInt8 → Option Dhcp.Bytes)
    (s : Dhcp.ServerSend) (hs : (∃ q, s = .offer q) ∨ (∃ q, s = .ackRequest q))
    (mm : Dhcp.Message) (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool)
    (t1 t2 : Option Duration)
    (hcfg : ∀ t, (want t).isSome = true → Dhcp.isConfigParam t = true)
    (hrest : ∀ t, t ≠ 58 → t ≠ 59 → Dhcp.isConfigParam t = true → mm.opts t = want t)
    (h58 : mm.opts 58 = (pickT c1 a.value).map durBytes)
    (h59 : mm.opts 59 = (pickT c2 b.value).map durBytes)
    (hta : TimerOk (want 58) (s.req.requests 58) t1 a)
    (htb : TimerOk (want 59) (s.req.requests 59) t2 b)
    (h51 : mm.durationOpt 51 = some (durOf lease))
    (hbest : ∀ x y, fitB lease a b x y = true → rankN a b x y ≤ rankN a b c1 c2) :
    Dhcp.ServerParamsMust self want s mm := by
  have hr51 := rule51 s hs
  -- the clauses, for either message
  have cl1 : ∀ c, Dhcp.isConfigParam c = true → want c = none →
      ((c ≠ 58 ∧ c ≠ 59) ∨ s.req.requests c = true) → mm.has c = false := by
    intro c hc hwn hcond
    by_cases e58 : c = 58
    · subst e58
      have hq : s.req.requests 58 = true := by simpa using hcond
      have hs' : a.selected = false := by
        cases hsa : a.selected
        · rfl
        · obtain ⟨d, -, hw⟩ := hta.sel hsa; rw [hwn] at hw; cases hw
      have hu := hta.unsel hs'
      rw [hwn, hq] at hu
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hu
      simp [Dhcp.Message.has, h58, hu, pickT]
    by_cases e59 : c = 59
    · subst e59
      have hq : s.req.requests 59 = true := by simpa using hcond
      have hs' : b.selected = false := by
        cases hsb : b.selected
        · rfl
        · obtain ⟨d, -, hw⟩ := htb.sel hsb; rw [hwn] at hw; cases hw
      have hu := htb.unsel hs'
      rw [hwn, hq] at hu
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hu
      simp [Dhcp.Message.has, h59, hu, pickT]
    simp [Dhcp.Message.has, hrest c e58 e59 hc, hwn]
  have cl2 : ∀ c v, Dhcp.isConfigParam c = true → want c = some v →
      mm.opts c = some v ∨ mm.opts c = none := by
    intro c v hc hwv
    by_cases e58 : c = 58
    · subst e58
      cases hp : pickT c1 a.value with
      | none => right; rw [h58, hp]; rfl
      | some d =>
        left
        obtain ⟨-, hv⟩ := pickT_some hp
        cases hsa : a.selected
        · have hu := hta.unsel hsa
          rw [hwv] at hu
          simp only [Option.isSome_some, ↓reduceIte] at hu
          rw [hu] at hv; cases hv
        · obtain ⟨d', hv', hw⟩ := hta.sel hsa
          rw [hv, Option.some.injEq] at hv'
          subst hv'
          rw [h58, hp, ← hwv, hw]; rfl
    by_cases e59 : c = 59
    · subst e59
      cases hp : pickT c2 b.value with
      | none => right; rw [h59, hp]; rfl
      | some d =>
        left
        obtain ⟨-, hv⟩ := pickT_some hp
        cases hsb : b.selected
        · have hu := htb.unsel hsb
          rw [hwv] at hu
          simp only [Option.isSome_some, ↓reduceIte] at hu
          rw [hu] at hv; cases hv
        · obtain ⟨d', hv', hw⟩ := htb.sel hsb
          rw [hv, Option.some.injEq] at hv'
          subst hv'
          rw [h59, hp, ← hwv, hw]; rfl
    left; rw [hrest c e58 e59 hc, hwv]
  -- every other reply that meets the rules carries no more
  have cl3 : ∀ m' : Dhcp.Message,
      (∀ c, (Dhcp.isConfigParam c && (want c).isSome) = false → c ≠ 52 →
        m'.opts c = mm.opts c ∨ (m'.opts c = none ∧ Dhcp.serverOptionRule s c ≠ .must)) →
      (∀ c, (Dhcp.isConfigParam c && (want c).isSome) = true →
        m'.opts c = want c ∨ m'.opts c = none) →
      Dhcp.ServerTimesMust m' → (∃ b', Dhcp.Conforms b' m') →
      Dhcp.carried want m' (Dhcp.allCodes.filter s.req.requests) ≤
          Dhcp.carried want mm (Dhcp.allCodes.filter s.req.requests) ∧
        (Dhcp.carried want m' (Dhcp.allCodes.filter s.req.requests) =
            Dhcp.carried want mm (Dhcp.allCodes.filter s.req.requests) →
          Dhcp.carried want m' Dhcp.allCodes ≤ Dhcp.carried want mm Dhcp.allCodes) := by
    intro m' hns hsel htimes ⟨b', hconf⟩
    -- the lease time
    have h51' : m'.opts 51 = mm.opts 51 := by
      rcases hns 51 (by simp [cfg51]) (by decide) with h | ⟨-, h⟩
      · exact h
      · exact absurd hr51 h
    have hd51 : m'.durationOpt 51 = some (durOf lease) := by
      rw [← h51]; simp [Dhcp.Message.durationOpt, Dhcp.Message.value, h51']
    -- the timers
    obtain ⟨p58, k58⟩ := timer_alt want mm m' 58 c1 a t1 (s.req.requests 58) hta h58
      (conf_timer b' m' hconf 58 (Or.inl rfl))
      (fun h => hsel 58 (by simp [cfg58, h]))
      (fun h => (hns 58 (by simp [h]) (by decide)).imp id And.left)
    obtain ⟨p59, k59⟩ := timer_alt want mm m' 59 c2 b t2 (s.req.requests 59) htb h59
      (conf_timer b' m' hconf 59 (Or.inr rfl))
      (fun h => hsel 59 (by simp [cfg59, h]))
      (fun h => (hns 59 (by simp [h]) (by decide)).imp id And.left)
    have hd58 := dur_alt m' 58 a rfl hta.wire p58
    have hd59 := dur_alt m' 59 b rfl htb.wire p59
    have hfit : fitB lease a b (m'.opts 58).isSome (m'.opts 59).isSome = true := by
      have ht := (times_iff m' lease _ _ hd51 hd58 hd59).1 htimes
      have e1 : ((m'.opts 58).isSome && a.value.isNone) = false := by
        cases ho : m'.opts 58 with
        | none => rfl
        | some x => obtain ⟨d, hv, -⟩ := p58 x ho; simp [hv]
      have e2 : ((m'.opts 59).isSome && b.value.isNone) = false := by
        cases ho : m'.opts 59 with
        | none => rfl
        | some x => obtain ⟨d, hv, -⟩ := p59 x ho; simp [hv]
      simp only [fitB, e1, e2, ht, Bool.not_false, Bool.and_self]
    have hrank := hbest _ _ hfit
    rw [rank_eq, rank_eq] at hrank
    obtain ⟨hR, hU⟩ := rank_order _ _ _ _ _ _ _ _ _ _ _ _
      (share_le c1 a.selected a.requested) (share_le c2 b.selected b.requested)
      (kk_le c1) (kk_le c2) (kk_le _) (kk_le _) hrank
    -- the other codes
    have hmono : ∀ g : UInt8 → Bool,
        ((Dhcp.allCodes.filter g).filter (fun c => !isT c && carries want m' c)).length ≤
          ((Dhcp.allCodes.filter g).filter (fun c => !isT c && carries want mm c)).length := by
      intro g
      apply len_mono
      intro c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢
      refine ⟨hc.1, ?_⟩
      have hw : (want c).isSome = true := by
        unfold carries at hc; simp only [Bool.and_eq_true] at hc; exact hc.2.1
      have hcf := hcfg c hw
      have h58n : c ≠ 58 := fun he => by subst he; simp [isT] at hc
      have h59n : c ≠ 59 := fun he => by subst he; simp [isT] at hc
      unfold carries
      rw [hrest c h58n h59n hcf]
      simp [hw]
    have hall := hmono (fun _ => true)
    rw [List.filter_true] at hall
    have hreq := hmono s.req.requests
    rw [carried_split, carried_split, carried_split_all, carried_split_all,
      timer_carries want mm 58 c1 a t1 (s.req.requests 58) hta h58,
      timer_carries want mm 59 c2 b t2 (s.req.requests 59) htb h59,
      k58, k59, ← hta.requested, ← htb.requested, rq_req, rq_req, rq_req, rq_req,
      rq_all c1 a.selected a.requested, rq_all c2 b.selected b.requested,
      rq_all (m'.opts 58).isSome a.selected a.requested,
      rq_all (m'.opts 59).isSome b.selected b.requested]
    constructor
    · omega
    · intro he
      have hRe : rq (m'.opts 58).isSome a.selected a.requested +
          rq (m'.opts 59).isSome b.selected b.requested =
          rq c1 a.selected a.requested + rq c2 b.selected b.requested := by omega
      have := hU hRe
      omega
  unfold Dhcp.ServerParamsMust
  rcases hs with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨fun c hc hwn hcond => cl1 c hc hwn ?_, cl2, ?_⟩
    · simpa using hcond
    · intro m' _ _ _ hns hsel _ htimes _ hb'
      obtain ⟨b', hconf, -⟩ := hb'
      exact cl3 m' hns hsel htimes ⟨b', hconf⟩
  · refine ⟨fun c hc hwn hcond => cl1 c hc hwn ?_, cl2, ?_⟩
    · simpa using hcond
    · intro m' _ _ _ hns hsel _ htimes _ hb'
      obtain ⟨b', hconf, -⟩ := hb'
      exact cl3 m' hns hsel htimes ⟨b', hconf⟩

end DhcpServerGrantMax

end

section

/-! # The values chosen for an offer or acknowledgement

With a binding, a value the RFC 2131 section 4.3.1 rules choose is either
the one they choose with no binding or one of the binding's parameters
(`want_split`). So when the binding's parameters are configuration
parameters, every chosen value is for a configuration code (`want_cfg`),
and every chosen value fits one option (`want_len`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerChoice DhcpServerParams
  DhcpServerBudget DhcpServerInformFacts DhcpServerFit

namespace DhcpServerGrantWant

theorem want_split (c : server.config.Config) (B : Option Dhcp.Binding) (net : Dhcp.IPv4)
    (m : Dhcp.Message) (t : UInt8) (v : Dhcp.Bytes) (h : wantOf c B net m t = some v) :
    wantOf c none net m t = some v ∨ B.bind (fun b => b.params t) = some v := by
  unfold wantOf Dhcp.ServerConfig.configured Dhcp.ServerConfig.later at *
  simp only [Option.bind_none] at *
  generalize B.bind (fun b => b.params t) = Bp at h ⊢
  generalize (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) t = C at h ⊢
  generalize (m.opts 60).bind (fun cls =>
    if (specCfg c).understandsClass cls then (specCfg c).perClass cls t else none) = K at h ⊢
  generalize (specCfg c).perSubnet ((specCfg c).subnetOf net) t = S at h ⊢
  generalize (specCfg c).explicit t = E at h ⊢
  generalize (specCfg c).hostReq net t = H at h ⊢
  cases hq : m.requests t
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases Bp with
    | none => left; simpa using h
    | some x =>
      by_cases hx : H = some x
      · left; simpa [hx] using h
      · right
        simp only [hx, ↓reduceIte] at h
        simpa using h
  · simp only [hq, ↓reduceIte] at h ⊢
    cases Bp <;> cases C <;> cases K <;> cases S <;> cases E <;> cases H <;> simp_all

/-- With configuration parameters in the binding, a chosen value is for a
configuration code. -/
theorem want_cfg (c : server.config.Config) (hc : CfgOk c) (B : Option Dhcp.Binding)
    (net : Dhcp.IPv4) (m : Dhcp.Message)
    (hB : ∀ t, (B.bind (fun b => b.params t)).isSome = true → Dhcp.isConfigParam t = true)
    (t : UInt8) (h : (wantOf c B net m t).isSome = true) : Dhcp.isConfigParam t = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rcases want_split c B net m t v hv with h1 | h1
  · have hs := want_some_selected c hc net m t (by rw [h1]; rfl)
    simp only [selected, Bool.and_eq_true] at hs
    exact hs.1.1
  · exact hB t (by rw [h1]; rfl)

/-- A chosen value fits one option. -/
theorem want_len (c : server.config.Config) (hc : CfgOk c) (B : Option Dhcp.Binding)
    (net : Dhcp.IPv4) (m : Dhcp.Message)
    (hB : ∀ t v, B.bind (fun b => b.params t) = some v → v.length ≤ 255)
    (t : UInt8) (v : Dhcp.Bytes) (h : wantOf c B net m t = some v) : v.length ≤ 255 := by
  rcases want_split c B net m t v h with h1 | h1
  · have := DhcpServerFit.want_len c hc net m (DhcpRead.toW t) v (by
      have : oct (DhcpRead.toW t) = t := DhcpRead.ofW_toW t
      rw [this]; exact h1)
    have := costOf_le c hc (DhcpRead.toW t)
    omega
  · exact hB t v h1

end DhcpServerGrantWant

end
