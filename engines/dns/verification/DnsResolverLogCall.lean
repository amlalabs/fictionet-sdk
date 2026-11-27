import DnsResolverLogStep

/-! # The events each call shows, and `Inv2` across calls

`eventsOf2`: a `Lookup` input that began a lookup shows `begin` with its
request; a `Drain` that took an output shows it with the clock; a reply handed
in the way the stack hands one in (`Call.reply`) that names a lookup shows
the reply for that lookup's handle, with the clock and the server the route
names (the UDP source, or a TCP connection's remote end). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Classical

/-- The server a reply on `route` came from. -/
noncomputable def srcOf {L S A C Q P X : Usize} (s : Dns L S A C Q P X) : Route → Option Dns.Endpoint
  | .Udp _ rem => some (epOf rem)
  | .Tcp key =>
    match Option.ofResult (reply.connection_remote s.connections s.connection_count key) with
    | some (some e) => some (epOf e)
    | _ => none

/-- What one call shows of the lookups. -/
noncomputable def eventsOf2 {B : Type} {L S A C Q P X R : Usize} (s : Dns L S A C Q P X)
    (c : Call S B R) (a : Returned) (s' : Dns L S A C Q P X) : List (LEv S) :=
  match c, a with
  | .step (.Lookup req), _ =>
    if (∃ p ∈ live s'.lookups, p.request = req) ∧
        ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) then [.begin req] else []
  | .step .Drain, .stepped (some o) => [.out s.now o]
  | .reply route _, .replied at_ _ =>
    match (live s.lookups)[at_.val]? with
    | some p => [.reply p.request.handle s.now (srcOf s route)]
    | none => []
  | _, _ => []

/-- A reply event keeps `Inv2` when nothing is queued. -/
theorem Inv2.snoc_reply {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (hn : NoQ s) (hh : U64) (src : Option Dns.Endpoint) :
    Inv2 m (tr ++ [.reply hh s.now src]) s := by
  have hlife : ∀ h', lifeOf (tr ++ [.reply hh s.now src]) h' = lifeOf tr h' ++ [.reply hh s.now src] := by
    intro h'; rw [lifeOf_snoc]; rfl
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ h' d,
      recordOfServer (tr ++ [.reply hh s.now src]) xs s.now.val h' d =
        recordOfServer tr xs s.now.val h' d ++ (bevOf h' d (.reply hh s.now src : LEv S)).toList := by
    intro xs hxs h' d
    unfold recordOfServer
    rw [qsends_noq _ _ _ xs (hn xs hxs), hlife, List.filterMap_append]
    simp only [List.append_nil]
    cases hb : bevOf h' d (.reply hh s.now src : LEv S) <;> simp [hb]
  have hcnt : ∀ xs, QueueProofs.Holds s.output xs → ∀ h' d,
      sendCount (recordOfServer (tr ++ [.reply hh s.now src]) xs s.now.val h' d) =
        sendCount (recordOfServer tr xs s.now.val h' d) := by
    intro xs hxs h' d
    rw [hrec xs hxs, sendCount_append]
    have : sendCount (bevOf h' d (.reply hh s.now src : LEv S)).toList = 0 := by
      simp only [bevOf]
      split <;> rfl
    omega
  have hwk : ∀ xs, QueueProofs.Holds s.output xs → ∀ h',
      workOf (tr ++ [.reply hh s.now src]) xs h' = workOf tr xs h' := by
    intro xs hxs h'
    unfold workOf
    rw [lifeOf_snoc]
    simp [LEv.begins, List.countP_append, LEv.queryOf]
  refine ⟨h.slots, h.handles, fun p hp => ?_, h.servers, h.queries, fun e he t ht => ?_,
    fun xs hxs h' d => ?_, fun xs hxs p hp j hj hjc t0 ht0 => ?_,
    fun xs hxs p hp j hj hjc => by rw [hcnt xs hxs]; exact h.counted xs hxs p hp j hj hjc,
    fun xs hxs p hp d hd => by rw [hcnt xs hxs]; exact h.strays xs hxs p hp d hd, h.sendsCap,
    fun xs hxs h' d hnl => by rw [hcnt xs hxs]; exact h.capped xs hxs h' d hnl,
    fun xs hxs p hp => by rw [hwk xs hxs]; exact h.worked xs hxs p hp,
    fun xs hxs h' hnl => by rw [hwk xs hxs]; exact h.workCap xs hxs h' hnl⟩
  · rw [lastBegin_snoc]; exact h.begun p hp
  · rcases List.mem_append.mp he with he | he
    · exact h.clock e he t ht
    · simp at he; subst he; simp [LEv.time?] at ht; omega
  · rw [hrec xs hxs]
    cases hb : bevOf h' d (.reply hh s.now src : LEv S) with
    | none => simpa using h.backoff xs hxs h' d
    | some b =>
      have : b = .reply := by
        simp only [bevOf] at hb
        split at hb
        · exact (Option.some.inj hb).symm
        · cases hb
      subst this
      exact (h.backoff xs hxs h' d).snoc_reply
  · rw [hrec xs hxs] at ht0
    cases hb : bevOf p.request.handle (serverOf p.request j hj) (.reply hh s.now src : LEv S) with
    | none => rw [hb] at ht0; simp at ht0; exact h.armed xs hxs p hp j hj hjc t0 ht0
    | some b =>
      have : b = .reply := by
        simp only [bevOf] at hb
        split at hb
        · exact (Option.some.inj hb).symm
        · cases hb
      subst this
      rw [hb] at ht0
      simp only [Option.toList_some, lastSend_snoc_reply] at ht0
      cases ht0

/-- A `Drain` moves the queue's first output to the run's events, at the clock. -/
theorem drain_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (out : Option Output) (s' : Dns L S A C Q P X) (h : K m tr s)
    (hd : Dns.step s .Drain = ok (out, s')) :
    K m (tr ++ (match out with | some o => [LEv.out s.now o] | none => [])) s' := by
  obtain ⟨xs, hxs⟩ := h.2
  unfold Dns.step at hd
  ok_simp hd
  obtain ⟨o, q, hpop, hd⟩ := hd
  obtain ⟨q', hpop', hh'⟩ := QueueProofs.pop_spec s.output xs hxs
  rw [hpop, ok_eq_ok, Prod.mk.injEq] at hpop'
  obtain ⟨rfl, rfl⟩ := hpop'
  cases xs with
  | nil =>
    simp only [List.head?_nil] at hd
    rw [ok_eq_ok, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.append_nil]
    refine ⟨Inv2.general h.1 rfl rfl (RowsSame.refl _) rfl (fun ys hys => ⟨[], hxs, ?_, ?_, ?_⟩),
      _, hh'⟩
    · intro y hy; rw [QueueProofs.holds_unique _ _ _ hys hh'] at hy; cases hy
    · intro hh d t; rw [QueueProofs.holds_unique _ _ _ hys hh']; rfl
    · intro hh; rw [QueueProofs.holds_unique _ _ _ hys hh']; exact Nat.le_refl _
  | cons x rest =>
    simp only [List.head?_cons, List.tail_cons] at hd hh'
    obtain ⟨o1, ho1, hd⟩ := DnsResolverInv.bind_eq_ok.mp hd
    rw [ok_eq_ok, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only
    have hbev : ∀ hh d, bevOf hh d (LEv.out s.now o1 : LEv S) = qsendOf hh d s.now.val x := by
      intro hh d
      cases x with
      | Query h' r id q opt =>
        unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1
        cases r <;> rfl
      | Connect l r => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
      | Close k => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
      | Failed hf w => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
    have hrec : ∀ ys, QueueProofs.Holds q ys → ∀ hh d,
        recordOfServer (tr ++ [LEv.out s.now o1]) ys s.now.val hh d =
          recordOfServer tr (x :: rest) s.now.val hh d := by
      intro ys hys hh d
      rw [QueueProofs.holds_unique _ _ _ hys hh']
      unfold recordOfServer
      rw [lifeOf_snoc]
      simp only [LEv.begins, Bool.false_eq_true, ↓reduceIte, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, hbev, List.append_assoc]
      cases qsendOf hh d s.now.val x <;> simp
    have hwork : ∀ ys, QueueProofs.Holds q ys → ∀ hh,
        workOf (tr ++ [LEv.out s.now o1]) ys hh = workOf tr (x :: rest) hh := by
      intro ys hys hh
      rw [QueueProofs.holds_unique _ _ _ hys hh']
      have hq1 : LEv.queryOf hh (LEv.out s.now o1 : LEv S) = qIs hh x := by
        cases x with
        | Query h' r id q opt =>
          unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
        | Connect l r => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
        | Close k => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
        | Failed hf w => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
      unfold workOf
      rw [lifeOf_snoc]
      simp only [LEv.begins, Bool.false_eq_true, ↓reduceIte, List.countP_append, List.countP_cons,
        List.countP_nil, hq1]
      cases qIs hh x <;> simp; omega
    refine ⟨⟨h.1.slots, h.1.handles, fun p hp => ?_, h.1.servers, fun ys hys hh route id qq opt hm => ?_,
      fun e he t ht => ?_, fun ys hys hh d => ?_, fun ys hys p hp j hj hjc t0 ht0 => ?_,
      fun ys hys p hp j hj hjc => ?_, fun ys hys p hp d hd => ?_, h.1.sendsCap,
      fun ys hys hh d hnl => ?_, fun ys hys p hp => ?_, fun ys hys hh hnl => ?_⟩, _, hh'⟩
    rotate_left 5
    · simp only; rw [hrec ys hys]; exact h.1.counted _ hxs p hp j hj hjc
    · simp only; rw [hrec ys hys]; exact h.1.strays _ hxs p hp d hd
    · simp only; rw [hrec ys hys]; exact h.1.capped _ hxs hh d hnl
    · simp only; rw [hwork ys hys]; exact h.1.worked _ hxs p hp
    · simp only; rw [hwork ys hys]; exact h.1.workCap _ hxs hh hnl
    · rw [lastBegin_snoc]; exact h.1.begun p hp
    · rw [QueueProofs.holds_unique _ _ _ hys hh'] at hm
      exact h.1.queries _ hxs hh route id qq opt (List.mem_cons_of_mem _ hm)
    · rcases List.mem_append.mp he with he | he
      · exact h.1.clock e he t ht
      · simp at he; subst he; simp [LEv.time?] at ht; simp only; omega
    · simp only; rw [hrec ys hys]; exact h.1.backoff _ hxs hh d
    · simp only at ht0; rw [hrec ys hys] at ht0; exact h.1.armed _ hxs p hp j hj hjc t0 ht0

theorem ofResult_ok {α : Type} (x : α) : Option.ofResult (ok x : Result α) = some x := by
  unfold Option.ofResult
  simp

/-- The reply's event makes it the last of its server's record. -/
theorem replyLast_of_event {L S A C Q P X : Usize} (tr : List (LEv S)) (s : Dns L S A C Q P X)
    (hsl : SlotsOk s.lookups) (at_ : Usize) (route : Route) (p0 : Pending S A)
    (hp0 : (live s.lookups)[at_.val]? = some p0) :
    ReplyLast (tr ++ [.reply p0.request.handle s.now (srcOf s route)]) s at_ route := by
  intro p hp slot k hslot hrs hk hkc
  rw [hp0] at hp; cases hp
  have hat : at_.val < s.lookups.count.val := by
    have := (List.getElem?_eq_some_iff.mp hp0).1; rw [live_length _ hsl] at this; exact this
  obtain ⟨o, -, -, hsL, hrowAt⟩ := rowAt_slot _ _ hsl at_ slot hat hslot
  have hrow : s.lookups.rows.val[slot.val]? = some p0 := by
    have : (live s.lookups)[at_.val]? = s.lookups.rows.val[slot.val]? := by
      rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt]
    rw [← this]; exact hp0
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index _ slot p0 hrow
  have hsrc : srcOf s route = some (serverOf p0.request k.val hk) := by
    unfold reply.Dns.route_server at hrs
    rw [hidx, bind_ok] at hrs
    cases route with
    | Udp loc rem =>
      obtain ⟨k', hk', -, -, hat'⟩ := DnsEngineTakeReplyServer.server_at_spec p0 rem
      simp only at hrs
      rw [hrs, ok_eq_ok] at hk'; subst hk'
      have hc : k.val < (if p0.request.server_count < S then p0.request.server_count else S).val := by
        unfold cntOf at hkc; split <;> scalar_tac
      simp only [srcOf, serverOf, Option.some.injEq]
      exact (hat' hk hc).symm
    | Tcp key =>
      simp only at hrs
      obtain ⟨o', ho', hrs⟩ := DnsResolverInv.bind_eq_ok.mp hrs
      cases o' with
      | none =>
        have := server_count_cnt _ _ hrs
        omega
      | some remote =>
        obtain ⟨k', hk', -, -, hat'⟩ := DnsEngineTakeReplyServer.server_at_spec p0 remote
        simp only at hrs
        rw [hrs, ok_eq_ok] at hk'; subst hk'
        have hc : k.val < (if p0.request.server_count < S then p0.request.server_count else S).val := by
          unfold cntOf at hkc; split <;> scalar_tac
        simp only [srcOf, ho', ofResult_ok]
        simp only [serverOf, Option.some.injEq]
        exact (hat' hk hc).symm
  rw [lifeOf_snoc]
  simp only [LEv.begins, Bool.false_eq_true, ↓reduceIte, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  simp only [bevOf, hsrc, and_self, ↓reduceIte]
  exact lastSend_snoc_reply _

theorem handle_used {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (req : Lookup S)
    (h : ∃ p ∈ live s.lookups, p.request = req) : ∃ p ∈ live s.lookups, p.request.handle = req.handle := by
  obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, hp, rfl⟩

/-- A `Lookup` input keeps `K`, with the begin event when it began a lookup. -/
theorem lookup_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (out : Option Output) (s' : Dns L S A C Q P X)
    (h : K m tr s) (hl : Dns.lookup s req = ok (out, s')) :
    K m (tr ++ (if (∃ p ∈ live s'.lookups, p.request = req) ∧
        ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) then [.begin req] else [])) s' := by
  unfold Dns.lookup at hl
  ok_simp hl
  obtain ⟨b, hb, hl⟩ := hl
  split at hl
  · rw [ok_eq_ok, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨hA, hB⟩ => hB (handle_used s req hA))),
      List.append_nil]
    exact h
  · rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hfree := handle_free s req.handle h.1.slots hb
    have hnb : ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) :=
      fun ⟨p, hp, he⟩ => hfree p hp he
    ok_simp hl
    obtain ⟨b1, -, hl⟩ := hl
    split at hl
    · ok_simp hl
      obtain ⟨s1, hs1, hl⟩ := hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      unfold Dns.admit at hs1
      ok_simp hs1
      obtain ⟨bv, hbv, hs1⟩ := hs1
      have hnot : ∀ (s'' : Dns L S A C Q P X), live s''.lookups = live s.lookups →
          ¬ ((∃ p ∈ live s''.lookups, p.request = req) ∧ ¬ (∃ p ∈ live s.lookups,
            p.request.handle = req.handle)) := by
        rintro s'' he ⟨hA, -⟩
        rw [he] at hA
        exact hnb (handle_used s req hA)
      split at hs1
      · split at hs1
        · have hK := K.enqueue _ _ rfl h s1 hs1
          have hlv : live s1.lookups = live s.lookups := by
            unfold Dns.enqueue at hs1; ok_simp hs1; obtain ⟨res, q2, -, rfl⟩ := hs1; rfl
          rw [ite_eq_right_of_eq_false _ _ (eq_false (hnot s1 hlv)), List.append_nil]
          exact hK
        · rename_i hvt _
          subst hvt
          rcases begin_inv2 s req h hbv hfree s1 hs1 with ⟨hK, hA⟩ | rfl
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hA, hnb⟩)]; exact hK
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (hnot s1 rfl)), List.append_nil]; exact h
      · have hK := K.enqueue _ _ rfl h s1 hs1
        have hlv : live s1.lookups = live s.lookups := by
          unfold Dns.enqueue at hs1; ok_simp hs1; obtain ⟨res, q2, -, rfl⟩ := hs1; rfl
        rw [ite_eq_right_of_eq_false _ _ (eq_false (hnot s1 hlv)), List.append_nil]
        exact hK
    · rw [ok_eq_ok, Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨hA, hB⟩ => hB (handle_used s req hA))),
        List.append_nil]
      exact h

/-- The driver took every queued output: nothing is queued. -/
def Drained {L S A C Q P X : Usize} (s : Dns L S A C Q P X) : Prop := s.output.len.val = 0

theorem drained_noq {L S A C Q P X : Usize} {s : Dns L S A C Q P X} (h : Drained s) : NoQ s := by
  intro xs hxs x hx
  have := hxs.1
  unfold Drained at h
  rw [h] at this
  have : xs = [] := List.eq_nil_of_length_eq_zero this.symm
  subst this; cases hx

/-- Every call the stack makes (`Dns::step`, or a reply handed in through
`reply_lookup` and `take_reply`) keeps `K`, with the events it shows, when a
tick or a reply comes with nothing queued. -/
theorem call_K {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B) {m : Nat}
    {tr : List (LEv S)} {cfg : Config P X} {d : List (U16 × U16)} (s s' : Dns L S A C Q P X)
    (c : Call S B R) (a : Returned) (hi : Inv cfg d s) (h : K m tr s)
    (hm : m ≤ cfg.udp_minimum.val) (hL : L.val < 2 ^ 16)
    (hnt : ∀ at_ r msg, c ≠ .take at_ r msg)
    (hdr : (∃ e, c = .step (.Tick e)) ∨ (∃ r msg, c = .reply r msg) → Drained s)
    (hc : Called inst s c a s') :
    K m (tr ++ eventsOf2 s c a s') s' := by
  cases c with
  | take at_ r msg => exact absurd rfl (hnt at_ r msg)
  | reply route msg =>
    cases a with
    | stepped _ => cases hc
    | taken _ => cases hc
    | replied at_ t =>
      obtain ⟨-, htake, hnone⟩ := hc
      have hn := drained_noq (hdr (Or.inr ⟨route, msg, rfl⟩))
      by_cases hat : at_.val < s.lookups.count.val
      · obtain ⟨t', -, ht'⟩ := htake hat
        have hlen : at_.val < (live s.lookups).length := by rw [live_length _ h.1.slots]; exact hat
        obtain ⟨p0, hp0⟩ : ∃ p0, (live s.lookups)[at_.val]? = some p0 :=
          ⟨_, List.getElem?_eq_getElem hlen⟩
        have hev : eventsOf2 s (.reply route msg : Call S B R) (.replied at_ t) s' =
            [.reply p0.request.handle s.now (srcOf s route)] := by
          simp only [eventsOf2, hp0]
        rw [hev]
        have hJ : J m (tr ++ [.reply p0.request.handle s.now (srcOf s route)]) s :=
          ⟨Inv2.snoc_reply h.1 hn _ _, hn, h.2⟩
        exact K.of_J (take_reply_J inst s at_ route msg hJ
          (replyLast_of_event tr s h.1.slots at_ route p0 hp0) _ ht')
      · obtain ⟨-, hss⟩ := hnone hat
        rw [hss]
        have hnil : (live s.lookups)[at_.val]? = none := by
          rw [live_getElem? _ h.1.slots]; simp [hat]
        have hev : eventsOf2 s (.reply route msg : Call S B R) (.replied at_ t) s = [] := by
          simp only [eventsOf2, hnil]
        rw [hev, List.append_nil]; exact h
  | step input =>
    cases a with
    | taken _ => cases hc
    | replied _ _ => cases hc
    | stepped out =>
      have hst : Dns.step s input = ok (out, s') := hc
      cases input with
      | Lookup req =>
        unfold Dns.step at hst
        exact lookup_K s req out s' h hst
      | Drain =>
        have := drain_K s out s' h hst
        cases out with
        | none => simpa [eventsOf2] using this
        | some o => simpa [eventsOf2] using this
      | Tick e =>
        have hn := drained_noq (hdr (Or.inl ⟨e, rfl⟩))
        have hev : eventsOf2 s (.step (.Tick e) : Call S B R) (.stepped out) s' = [] := by
          simp [eventsOf2]
        rw [hev, List.append_nil]
        unfold Dns.step at hst
        ok_simp hst
        obtain ⟨i, -, hst⟩ := hst
        split at hst
        · ok_simp hst
          obtain ⟨s1, hs1, hst⟩ := hst
          simp only [Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst
          exact tick_K s e hi ⟨h.1, hn, h.2⟩ hm hL s1 hs1
        · rw [ok_eq_ok, Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst; exact h
      | _ =>
        have hev : ∀ (inp : Input S), (∀ req, inp ≠ .Lookup req) → inp ≠ .Drain →
            eventsOf2 s (.step inp : Call S B R) (.stepped out) s' = [] := by
          intro inp h1 h2
          cases inp <;> simp_all [eventsOf2]
        rw [hev _ (by intro _ h; cases h) (by intro h; cases h), List.append_nil]
        unfold Dns.step at hst
        ok_simp hst
        first
        | (obtain ⟨s1, hs1, hst⟩ := hst
           simp only [Prod.mk.injEq] at hst
           obtain ⟨-, rfl⟩ := hst
           first
           | exact established_K s _ h s1 hs1
           | exact lose_connection_K s _ h s1 hs1
           | exact remove_opening_K s _ _ h s1 hs1
           | exact abort_K s _ h s1 hs1
           | exact reduce_udp_K s _ _ h s1 hs1
           | exact cancel_K s _ h s1 hs1
           | (unfold Dns.entropy at hs1
              split at hs1 <;> (rw [ok_eq_ok] at hs1; subst hs1; exact h.same rfl rfl rfl)))
        | (simp only [Prod.mk.injEq] at hst
           obtain ⟨-, rfl⟩ := hst
           exact h.same rfl rfl rfl)

end DnsResolverLog
