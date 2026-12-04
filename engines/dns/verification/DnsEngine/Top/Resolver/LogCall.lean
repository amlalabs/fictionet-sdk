import DnsEngine.Step.Resolver.LogStep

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

/-- The peer of a query the driver took: the UDP destination, or the remote
end of the TCP connection it goes on. -/
noncomputable def peerOf {L S A C Q P X : Usize} (s : Dns L S A C Q P X) : Output → Option Dns.Endpoint
  | .Query _ route _ _ _ => srcOf s route
  | _ => none

/-- The queue's outputs, oldest first. -/
noncomputable def qOf {Q : Usize} (q : fictionet_core.queue.Queue Queued Q) : List Queued :=
  if h : ∃ xs, QueueProofs.Holds q xs then Classical.choose h else []

theorem qOf_eq {Q : Usize} {q : fictionet_core.queue.Queue Queued Q} {xs : List Queued}
    (h : QueueProofs.Holds q xs) : qOf q = xs := by
  unfold qOf
  split
  · rename_i hh
    exact QueueProofs.holds_unique _ _ _ (Classical.choose_spec hh) h
  · rename_i hh
    exact absurd ⟨xs, h⟩ hh

/-- The work the lookup with handle `h` has left, or none. -/
noncomputable def remOf {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (h : U64) : Nat :=
  match (live s.lookups).find? (fun p => decide (p.request.handle = h)) with
  | some p => p.remaining.val
  | none => 0

/-- What the lookup `h` still holds of its work: its queries still queued and
the work it has left. -/
noncomputable def wst {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (h : U64) : Nat :=
  (qOf s.output).countP (qIs h) + remOf s h

/-- RFC 1035 7.1: the work each lookup that lived through a call spent in it
on actions that are not transmissions, one event per unit. -/
noncomputable def spendsOf {L S A C Q P X : Usize} (s s' : Dns L S A C Q P X) : List (LEv S) :=
  (live s'.lookups).flatMap fun p' =>
    if ∃ p ∈ live s.lookups, p.request.handle = p'.request.handle then
      List.replicate (wst s p'.request.handle - wst s' p'.request.handle) (.spend p'.request.handle)
    else []

/-- The end of every lookup that lived at the start of a call and not at its end. -/
noncomputable def endsOf {L S A C Q P X : Usize} (s s' : Dns L S A C Q P X) : List (LEv S) :=
  (live s.lookups).filterMap fun p =>
    if ∃ p' ∈ live s'.lookups, p'.request.handle = p.request.handle then none
    else some (.ended p.request.handle)

/-- A request the engine admits: room for it, and a valid request. -/
def Admits {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (req : Lookup S) : Prop :=
  Dns.lookup_room s = ok true ∧ lookup.valid req = ok true

/-- What a `Lookup` input shows: the begin of a request the engine admitted,
and its end when its lookup did not live (it timed out at once, or no slot
was free). -/
noncomputable def beginsOf {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (req : Lookup S)
    (s' : Dns L S A C Q P X) : List (LEv S) :=
  if ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) ∧ Admits s req then
    .begin req :: (if ∃ p ∈ live s'.lookups, p.request.handle = req.handle then []
      else [.ended req.handle])
  else []

/-- What one call shows of the lookups. -/
noncomputable def eventsOf2 {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (s : Dns L S A C Q P X) (c : Call S B R) (a : Returned) (s' : Dns L S A C Q P X) : List (LEv S) :=
  match c, a with
  | .step (.Lookup req), _ =>
    beginsOf s req s' ++ spendsOf s s' ++ endsOf s s'
  | .step .Drain, .stepped (some o) => [.out s.now o (peerOf s o)]
  | .step .Drain, _ => []
  | .reply route msg, .replied at_ _ =>
    (match (live s.lookups)[at_.val]? with
    | some p => [.reply p.request.handle s.now (srcOf s route) (factsOf inst route msg)]
    | none => []) ++ spendsOf s s' ++ endsOf s s'
  | _, _ => spendsOf s s' ++ endsOf s s'

theorem lifeOf_append_nb {S : Usize} (tr ev : List (LEv S)) (h : U64)
    (hev : ∀ e ∈ ev, e.begins h = false) : lifeOf (tr ++ ev) h = lifeOf tr h ++ ev := by
  induction ev using List.reverseRecOn with
  | nil => simp
  | append_singleton ev e ih =>
    rw [← List.append_assoc, lifeOf_snoc, ih (fun x hx => hev x (List.mem_append_left _ hx)),
      ite_eq_right_of_eq_false _ _ (eq_false (by
        rw [hev e (List.mem_append_right _ (List.mem_singleton_self _))]; decide)),
      List.append_assoc]

theorem lastBegin_append_nb {S : Usize} (tr ev : List (LEv S)) (h : U64)
    (hev : ∀ e ∈ ev, e.begins h = false) : lastBegin (tr ++ ev) h = lastBegin tr h := by
  induction ev using List.reverseRecOn with
  | nil => simp
  | append_singleton ev e ih =>
    rw [← List.append_assoc, lastBegin_snoc, ← ih (fun x hx => hev x (List.mem_append_left _ hx))]
    have he := hev e (List.mem_append_right _ (List.mem_singleton_self _))
    cases e with
    | begin r =>
      simp only [LEv.begins, decide_eq_false_iff_not] at he
      simp [he]
    | _ => rfl

/-- Whether an event is an output the driver took. -/
def LEv.isOut {S : Usize} : LEv S → Bool
  | .out .. => true
  | _ => false

/-- Events with no output the driver took and no begin of a live lookup keep
the facts `Inv2` holds for failure reasons. -/
theorem Inv2.ext6 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (ev : List (LEv S))
    (hnb : ∀ e ∈ ev, ∀ p ∈ live s.lookups, e.begins p.request.handle = false)
    (hno : ∀ e ∈ ev, e.isOut = false) :
    (∀ p ∈ live s.lookups, RowGood s.config (lifeOf (tr ++ ev) p.request.handle) p) ∧
    (∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
      j < cntOf p.request →
        (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤
          sendCount (recordOfServer (tr ++ ev) xs s.now.val p.request.handle (serverOf p.request j hj))) ∧
    (∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, p.request.edns = .Required →
      OptAll (lifeOf (tr ++ ev) p.request.handle) p.request.handle ∧
        ∀ r id q opt, Queued.Query p.request.handle r id q opt ∈ xs → opt.isSome) ∧
    (∀ xs, QueueProofs.Holds s.output xs → ∀ hh why, Queued.Failed hh why ∈ xs →
      FailReason s.config (tr ++ ev) hh why s.now.val) ∧
    (connsOf s).Pairwise (fun a b => a.key ≠ b.key) ∧
    (∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
      j < cntOf p.request →
        (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val ≤
          tcpSends (lifeOf (tr ++ ev) p.request.handle) p.request.handle (serverOf p.request j hj) +
            xs.countP (qTcpTo s p.request.handle (serverOf p.request j hj))) := by
  have hlife : ∀ p ∈ live s.lookups, lifeOf (tr ++ ev) p.request.handle = lifeOf tr p.request.handle ++ ev :=
    fun p hp => lifeOf_append_nb _ _ _ (fun e he => hnb e he p hp)
  have hbev : ∀ hh d, sendCount (ev.filterMap (bevOf hh d)) = 0 := by
    intro hh d
    unfold sendCount
    rw [List.countP_eq_zero]
    intro b hb
    obtain ⟨e, he, heb⟩ := List.mem_filterMap.mp hb
    cases e with
    | out t o pe => simp [LEv.isOut] at hno; exact absurd (hno _ he) (by simp)
    | reply h' t src fs =>
      simp only [bevOf] at heb
      split at heb
      · obtain rfl := Option.some.inj heb; simp [BEv.isSend]
      · cases heb
    | _ => simp [bevOf] at heb
  have htcp0 : ∀ hh d, tcpSends ev hh d = 0 := by
    intro hh d
    unfold tcpSends
    rw [List.countP_eq_zero]
    intro e he
    cases e with
    | out t o pe => exact absurd (hno _ he) (by simp [LEv.isOut])
    | _ => simp
  refine ⟨fun p hp => ?_, fun xs hxs p hp j hj hjc => ?_, fun xs hxs p hp hr => ?_,
    fun xs hxs hh why hm => (h.fails xs hxs hh why hm).extend ev, h.keysOk,
    fun xs hxs p hp j hj hjc => ?_⟩
  · rw [hlife p hp]
    exact RowGood.life (fun e he => List.mem_append_left _ he) (h.rowsGood p hp)
  · have := h.countedGe xs hxs p hp j hj hjc
    unfold recordOfServer at this ⊢
    rw [hlife p hp, List.filterMap_append, sendCount_append, sendCount_append, hbev]
    rw [sendCount_append] at this
    omega
  · obtain ⟨h1, h2⟩ := h.optOk xs hxs p hp hr
    refine ⟨fun t r id q opt pe hm => ?_, h2⟩
    rw [hlife p hp] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h1 t r id q opt pe hm
    · exact absurd (hno _ hm) (by simp [LEv.isOut])
  · rw [hlife p hp]
    unfold tcpSends at htcp0 ⊢
    rw [List.countP_append, htcp0]
    have := h.tcpGe xs hxs p hp j hj hjc
    unfold tcpSends at this
    omega

/-- A reply event keeps `Inv2` when nothing is queued. -/
theorem Inv2.snoc_reply {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (hn : NoQ s) (hh : U64) (src : Option Dns.Endpoint)
    (fs : ReplyFacts) :
    Inv2 m (tr ++ [.reply hh s.now src fs]) s := by
  have hlife : ∀ h', lifeOf (tr ++ [.reply hh s.now src fs]) h' = lifeOf tr h' ++ [.reply hh s.now src fs] := by
    intro h'; rw [lifeOf_snoc]; rfl
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ h' d,
      recordOfServer (tr ++ [.reply hh s.now src fs]) xs s.now.val h' d =
        recordOfServer tr xs s.now.val h' d ++ (bevOf h' d (.reply hh s.now src fs : LEv S)).toList := by
    intro xs hxs h' d
    unfold recordOfServer
    rw [qsends_noq _ _ _ xs (hn xs hxs), hlife, List.filterMap_append]
    simp only [List.append_nil]
    cases hb : bevOf h' d (.reply hh s.now src fs : LEv S) <;> simp [hb]
  have hcnt : ∀ xs, QueueProofs.Holds s.output xs → ∀ h' d,
      sendCount (recordOfServer (tr ++ [.reply hh s.now src fs]) xs s.now.val h' d) =
        sendCount (recordOfServer tr xs s.now.val h' d) := by
    intro xs hxs h' d
    rw [hrec xs hxs, sendCount_append]
    have : sendCount (bevOf h' d (.reply hh s.now src fs : LEv S)).toList = 0 := by
      simp only [bevOf]
      split <;> rfl
    omega
  have hwk : ∀ xs, QueueProofs.Holds s.output xs → ∀ h',
      workOf (tr ++ [.reply hh s.now src fs]) xs h' = workOf tr xs h' := by
    intro xs hxs h'
    unfold workOf
    rw [lifeOf_snoc]
    simp [LEv.begins, List.countP_append, LEv.worksFor, LEv.queryOf, LEv.isSpend]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.ext6 [.reply hh s.now src fs] (by simp [LEv.begins])
    (by simp [LEv.isOut])
  refine ⟨h.slots, h.handles, fun p hp => ?_, h.servers, h.queries, fun e he t ht => ?_,
    fun xs hxs h' d => ?_, fun xs hxs p hp j hj hjc t0 ht0 => ?_,
    fun xs hxs p hp j hj hjc => by rw [hcnt xs hxs]; exact h.counted xs hxs p hp j hj hjc,
    fun xs hxs p hp d hd => by rw [hcnt xs hxs]; exact h.strays xs hxs p hp d hd, h.sendsCap,
    fun xs hxs h' d hnl => by rw [hcnt xs hxs]; exact h.capped xs hxs h' d hnl,
    fun xs hxs p hp => by rw [hwk xs hxs]; exact h.worked xs hxs p hp,
    fun xs hxs h' hnl => by rw [hwk xs hxs]; exact h.workCap xs hxs h' hnl, e1, e2, e3, e4, e5, e6⟩
  · rw [lastBegin_snoc, endedIn_snoc]
    simp [LEv.begins, LEv.endsFor, (h.begun p hp).1, (h.begun p hp).2]
  · rcases List.mem_append.mp he with he | he
    · exact h.clock e he t ht
    · simp at he; subst he; simp [LEv.time?] at ht; omega
  · rw [hrec xs hxs]
    cases hb : bevOf h' d (.reply hh s.now src fs : LEv S) with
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
    cases hb : bevOf p.request.handle (serverOf p.request j hj) (.reply hh s.now src fs : LEv S) with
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
    K m (tr ++ (match out with | some o => [LEv.out s.now o (peerOf s o)] | none => [])) s' := by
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
    refine ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨[], hxs, by
      rw [QueueProofs.holds_unique _ _ _ hys hh']; rfl, fun hh why hm => by
        rw [QueueProofs.holds_unique _ _ _ hys hh'] at hm; cases hm⟩), _, hh'⟩
  | cons x rest =>
    simp only [List.head?_cons, List.tail_cons] at hd hh'
    obtain ⟨o1, ho1, hd⟩ := DnsResolverInv.bind_eq_ok.mp hd
    rw [ok_eq_ok, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only
    have hbev : ∀ hh d, bevOf hh d (LEv.out s.now o1 (peerOf s o1) : LEv S) = qsendOf hh d s.now.val x := by
      intro hh d
      cases x with
      | Query h' r id q opt =>
        unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1
        cases r <;> rfl
      | Connect l r => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
      | Close k => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
      | Failed hf w => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
    have hrec : ∀ ys, QueueProofs.Holds q ys → ∀ hh d,
        recordOfServer (tr ++ [LEv.out s.now o1 (peerOf s o1)]) ys s.now.val hh d =
          recordOfServer tr (x :: rest) s.now.val hh d := by
      intro ys hys hh d
      rw [QueueProofs.holds_unique _ _ _ hys hh']
      unfold recordOfServer
      rw [lifeOf_snoc]
      simp only [LEv.begins, Bool.false_eq_true, ↓reduceIte, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, hbev, List.append_assoc]
      cases qsendOf hh d s.now.val x <;> simp
    have hwork : ∀ ys, QueueProofs.Holds q ys → ∀ hh,
        workOf (tr ++ [LEv.out s.now o1 (peerOf s o1)]) ys hh = workOf tr (x :: rest) hh := by
      intro ys hys hh
      rw [QueueProofs.holds_unique _ _ _ hys hh']
      have hq1 : LEv.worksFor hh (LEv.out s.now o1 (peerOf s o1) : LEv S) = qIs hh x := by
        cases x with
        | Query h' r id q opt =>
          unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1
          simp [LEv.worksFor, LEv.queryOf, LEv.isSpend, qIs]
        | Connect l r => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
        | Close k => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
        | Failed hf w => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; rfl
      unfold workOf
      rw [lifeOf_snoc]
      simp only [LEv.begins, Bool.false_eq_true, ↓reduceIte, List.countP_append, List.countP_cons,
        List.countP_nil, hq1]
      cases qIs hh x <;> simp; omega
    have hlife1 : ∀ hh, lifeOf (tr ++ [LEv.out s.now o1 (peerOf s o1)]) hh =
        lifeOf tr hh ++ [LEv.out s.now o1 (peerOf s o1)] := by
      intro hh; rw [lifeOf_snoc]; rfl
    have hrest : ∀ ys, QueueProofs.Holds q ys → ys = rest := fun ys hys =>
      QueueProofs.holds_unique _ _ _ hys hh'
    have hRG : ∀ p ∈ live s.lookups, RowGood s.config
        (lifeOf (tr ++ [LEv.out s.now o1 (peerOf s o1)]) p.request.handle) p := by
      intro p hp
      rw [hlife1]
      exact RowGood.life (fun e he => List.mem_append_left _ he) (h.1.rowsGood p hp)
    have hCG : ∀ ys, QueueProofs.Holds q ys → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
        j < cntOf p.request →
          (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤
            sendCount (recordOfServer (tr ++ [LEv.out s.now o1 (peerOf s o1)]) ys s.now.val
              p.request.handle (serverOf p.request j hj)) := by
      intro ys hys p hp j hj hjc
      rw [hrec ys hys]; exact h.1.countedGe _ hxs p hp j hj hjc
    have hOpt : ∀ ys, QueueProofs.Holds q ys → ∀ p ∈ live s.lookups, p.request.edns = .Required →
        OptAll (lifeOf (tr ++ [LEv.out s.now o1 (peerOf s o1)]) p.request.handle) p.request.handle ∧
          ∀ r id q' opt, Queued.Query p.request.handle r id q' opt ∈ ys → opt.isSome := by
      intro ys hys p hp hreq
      obtain ⟨h1, h2⟩ := h.1.optOk _ hxs p hp hreq
      refine ⟨fun t r id q' opt pe hm => ?_, fun r id q' opt hm => ?_⟩
      · rw [hlife1] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact h1 t r id q' opt pe hm
        · simp only [List.mem_singleton, LEv.out.injEq] at hm
          obtain ⟨-, ho, -⟩ := hm
          cases x with
          | Query h' r' id' q'' opt' =>
            unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1
            simp only [Output.Query.injEq] at ho
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ho
            exact h2 _ _ _ _ List.mem_cons_self
          | Connect l r' => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; cases ho
          | Close k => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; cases ho
          | Failed hf w => unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1; cases ho
      · rw [hrest ys hys] at hm
        exact h2 r id q' opt (List.mem_cons_of_mem _ hm)
    have hTcp : ∀ ys, QueueProofs.Holds q ys → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
        j < cntOf p.request →
          (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val ≤
            tcpSends (lifeOf (tr ++ [LEv.out s.now o1 (peerOf s o1)]) p.request.handle)
              p.request.handle (serverOf p.request j hj) +
            ys.countP (qTcpTo { s with output := q } p.request.handle (serverOf p.request j hj)) := by
      intro ys hys p hp j hj hjc
      rw [hrest ys hys, hlife1]
      have h1 := h.1.tcpGe _ hxs p hp j hj hjc
      have hqt : qTcpTo { s with output := q } p.request.handle (serverOf p.request j hj) =
          qTcpTo s p.request.handle (serverOf p.request j hj) := rfl
      rw [hqt]
      rw [List.countP_cons] at h1
      have hone : (if qTcpTo s p.request.handle (serverOf p.request j hj) x = true then 1 else 0) ≤
          tcpSends ([LEv.out s.now o1 (peerOf s o1)] : List (LEv S)) p.request.handle (serverOf p.request j hj) := by
        by_cases hq : qTcpTo s p.request.handle (serverOf p.request j hj) x = true
        · rw [iteT hq]
          cases x with
          | Query h' r id q' opt =>
            unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; subst ho1
            cases r with
            | Udp l rm => simp [qTcpTo] at hq
            | Tcp k =>
              simp only [qTcpTo, decide_eq_true_eq] at hq
              obtain ⟨rfl, hsd⟩ := hq
              simp [tcpSends, peerOf, hsd]
          | _ => simp [qTcpTo] at hq
        · rw [iteF hq]; exact Nat.zero_le _
      have happ : tcpSends (lifeOf tr p.request.handle ++ [LEv.out s.now o1 (peerOf s o1)])
          p.request.handle (serverOf p.request j hj) = tcpSends (lifeOf tr p.request.handle)
            p.request.handle (serverOf p.request j hj) +
          tcpSends ([LEv.out s.now o1 (peerOf s o1)] : List (LEv S)) p.request.handle (serverOf p.request j hj) :=
        List.countP_append
      rw [happ]
      omega
    refine ⟨⟨h.1.slots, h.1.handles, fun p hp => ?_, h.1.servers, fun ys hys hh route id qq opt hm => ?_,
      fun e he t ht => ?_, fun ys hys hh d => ?_, fun ys hys p hp j hj hjc t0 ht0 => ?_,
      fun ys hys p hp j hj hjc => ?_, fun ys hys p hp d hd => ?_, h.1.sendsCap,
      fun ys hys hh d hnl => ?_, fun ys hys p hp => ?_, fun ys hys hh hnl => ?_, hRG, hCG, hOpt,
      fun ys hys hh why hm => (h.1.fails _ hxs hh why (by
        rw [hrest ys hys] at hm; exact List.mem_cons_of_mem _ hm)).extend _, h.1.keysOk, hTcp⟩, _, hh'⟩
    rotate_left 5
    · simp only; rw [hrec ys hys]; exact h.1.counted _ hxs p hp j hj hjc
    · simp only; rw [hrec ys hys]; exact h.1.strays _ hxs p hp d hd
    · simp only; rw [hrec ys hys]; exact h.1.capped _ hxs hh d hnl
    · simp only; rw [hwork ys hys]; exact h.1.worked _ hxs p hp
    · simp only; rw [hwork ys hys]; exact h.1.workCap _ hxs hh hnl
    · rw [lastBegin_snoc, endedIn_snoc]
      simp [LEv.begins, LEv.endsFor, (h.1.begun p hp).1, (h.1.begun p hp).2]
    · rw [QueueProofs.holds_unique _ _ _ hys hh'] at hm
      exact h.1.queries _ hxs hh route id qq opt (List.mem_cons_of_mem _ hm)
    · rcases List.mem_append.mp he with he | he
      · exact h.1.clock e he t ht
      · simp at he; subst he; simp [LEv.time?] at ht; simp only; omega
    · simp only; rw [hrec ys hys]; exact h.1.backoff _ hxs hh d
    · simp only at ht0; rw [hrec ys hys] at ht0; exact h.1.armed _ hxs p hp j hj hjc t0 ht0

/-- The reply's event makes it the last of its server's record. -/
theorem replyLast_of_event {L S A C Q P X : Usize} (tr : List (LEv S)) (s : Dns L S A C Q P X)
    (hsl : SlotsOk s.lookups) (at_ : Usize) (route : Route) (p0 : Pending S A)
    (hp0 : (live s.lookups)[at_.val]? = some p0) (fs : ReplyFacts) :
    ReplyLast (tr ++ [.reply p0.request.handle s.now (srcOf s route) fs]) s at_ route := by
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

/-! ## Events that begin nothing, and the work a call spent -/

theorem eq_of_pairwise_key {α β : Type} {f : α → β} {l : List α}
    (hd : l.Pairwise (fun a b => f a ≠ f b)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.mp ha with hax | ha'
    · rcases List.mem_cons.mp hb with hbx | hb'
      · rw [hax, hbx]
      · subst hax; exact absurd he (hd.1 _ hb')
    · rcases List.mem_cons.mp hb with hbx | hb'
      · subst hbx; exact absurd he.symm (hd.1 _ ha')
      · exact ih hd.2 ha' hb'

theorem remOf_eq {L S A C Q P X : Usize} (s : Dns L S A C Q P X)
    (hd : (live s.lookups).Pairwise (fun a b => a.request.handle ≠ b.request.handle))
    (p : Pending S A) (hp : p ∈ live s.lookups) : remOf s p.request.handle = p.remaining.val := by
  unfold remOf
  have hs : ((live s.lookups).find? (fun x => decide (x.request.handle = p.request.handle))).isSome :=
    List.find?_isSome.mpr ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  rw [hq]
  have hqm := List.mem_of_find?_eq_some hq
  have hqh : q.request.handle = p.request.handle := by simpa using List.find?_some hq
  rw [eq_of_pairwise_key (f := fun a : Pending S A => a.request.handle) hd hqm hp hqh]

theorem spends_works {L S A C Q P X : Usize} (s0 s : Dns L S A C Q P X) (hh : U64) :
    ∀ (l : List (Pending S A)), l.Pairwise (fun a b => a.request.handle ≠ b.request.handle) →
    (l.flatMap fun p' =>
      if ∃ p ∈ live s0.lookups, p.request.handle = p'.request.handle then
        List.replicate (wst s0 p'.request.handle - wst s p'.request.handle) (.spend p'.request.handle)
      else ([] : List (LEv S))).countP (LEv.worksFor hh) =
    if (∃ p' ∈ l, p'.request.handle = hh) ∧ (∃ p ∈ live s0.lookups, p.request.handle = hh) then
      wst s0 hh - wst s hh else 0 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hd
    rw [List.pairwise_cons] at hd
    rw [List.flatMap_cons, List.countP_append, ih hd.2]
    have hrep : ∀ (n : Nat) (h' : U64), (List.replicate n (LEv.spend h' : LEv S)).countP (LEv.worksFor hh) =
        if h' = hh then n else 0 := by
      intro n h'
      rw [List.countP_replicate]
      by_cases he : h' = hh <;> simp [he, LEv.worksFor, LEv.queryOf, LEv.isSpend]
    by_cases hx : x.request.handle = hh
    · subst hx
      have hnl : ¬ ∃ p' ∈ l, p'.request.handle = x.request.handle :=
        fun ⟨p', hp', he⟩ => hd.1 p' hp' he.symm
      split
      · rename_i hc
        rw [hrep]; simp [hnl, hc]
      · rename_i hc
        simp [hnl, hc]
    · have hxc : (if ∃ p ∈ live s0.lookups, p.request.handle = x.request.handle then
          List.replicate (wst s0 x.request.handle - wst s x.request.handle) (.spend x.request.handle)
          else ([] : List (LEv S))).countP (LEv.worksFor hh) = 0 := by
        split
        · rw [hrep]; simp [hx]
        · rfl
      rw [hxc, Nat.zero_add]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨p', hp', he⟩, h2⟩; exact ⟨⟨p', List.mem_cons_of_mem _ hp', he⟩, h2⟩
      · rintro ⟨⟨p', hp', he⟩, h2⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact absurd he hx
        · exact ⟨⟨p', hp', he⟩, h2⟩

theorem spends_nb {L S A C Q P X : Usize} {d : Dns.Endpoint} (s0 s : Dns L S A C Q P X) (hh : U64) :
    ∀ e ∈ spendsOf s0 s, e.begins hh = false ∧ bevOf hh d e = none ∧ e.time? = none ∧
      e.endsFor hh = false := by
  intro e he
  unfold spendsOf at he
  obtain ⟨p', -, he⟩ := List.mem_flatMap.mp he
  split at he
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp he
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases he

/-- Events that carry no time, begin nothing, are no record entry and no
work, and end no live lookup keep `K`. -/
theorem K.tail {L S A C Q P X : Usize} {m : Nat} {tr ev : List (LEv S)} {s : Dns L S A C Q P X}
    (h : K m tr s)
    (hev : ∀ e ∈ ev, e.time? = none ∧ (∀ hh, e.begins hh = false ∧ e.worksFor hh = false ∧
      ∀ d, bevOf hh d e = none) ∧ ∀ p ∈ live s.lookups, e.endsFor p.request.handle = false) :
    K m (tr ++ ev) s := by
  obtain ⟨hi, xs, hxs⟩ := h
  have hlife : ∀ hh, lifeOf (tr ++ ev) hh = lifeOf tr hh ++ ev :=
    fun hh => lifeOf_append_nb _ _ hh (fun e he => ((hev e he).2.1 hh).1)
  have hrec : ∀ ys hh d t, recordOfServer (tr ++ ev) ys t hh d = recordOfServer tr ys t hh d := by
    intro ys hh d t
    unfold recordOfServer
    rw [hlife, List.filterMap_append, List.filterMap_eq_nil_iff.mpr
      (fun e he => ((hev e he).2.1 hh).2.2 d), List.append_nil]
  have hwork : ∀ ys hh, workOf (tr ++ ev) ys hh = workOf tr ys hh := by
    intro ys hh
    have h0 : ev.countP (LEv.worksFor hh) = 0 :=
      List.countP_eq_zero.mpr (fun e he => by rw [((hev e he).2.1 hh).2.1]; decide)
    unfold workOf
    rw [hlife, List.countP_append, h0, Nat.add_zero]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hi.ext6 ev (fun e he p _ => ((hev e he).2.1 _).1)
    (fun e he => by
      have := (hev e he).1
      cases e <;> simp_all [LEv.isOut, LEv.time?])
  refine ⟨⟨hi.slots, hi.handles, fun p hp => ?_, hi.servers, hi.queries, fun e he t ht => ?_,
    fun ys hys hh d => ?_, fun ys hys p hp j hj hjc t0 ht0 => ?_,
    fun ys hys p hp j hj hjc => ?_, fun ys hys p hp d hd => ?_, hi.sendsCap,
    fun ys hys hh d hnl => ?_, fun ys hys p hp => ?_, fun ys hys hh hnl => ?_, e1, e2, e3, e4, e5,
    e6⟩, xs, hxs⟩
  · rw [lastBegin_append_nb _ _ _ (fun e he => ((hev e he).2.1 _).1)]
    refine ⟨(hi.begun p hp).1, ?_⟩
    have h0 : ev.any (LEv.endsFor p.request.handle) = false :=
      List.any_eq_false.mpr (fun e he => by rw [(hev e he).2.2 p hp]; decide)
    unfold endedIn
    rw [hlife, List.any_append, h0, Bool.or_false]
    exact (hi.begun p hp).2
  · rcases List.mem_append.mp he with he | he
    · exact hi.clock e he t ht
    · rw [(hev e he).1] at ht; cases ht
  · rw [hrec]; exact hi.backoff ys hys hh d
  · rw [hrec] at ht0; exact hi.armed ys hys p hp j hj hjc t0 ht0
  · rw [hrec]; exact hi.counted ys hys p hp j hj hjc
  · rw [hrec]; exact hi.strays ys hys p hp d hd
  · rw [hrec]; exact hi.capped ys hys hh d hnl
  · rw [hwork]; exact hi.worked ys hys p hp
  · rw [hwork]; exact hi.workCap ys hys hh hnl

theorem K.ends {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} {s0 s : Dns L S A C Q P X}
    (h : K m tr s) : K m (tr ++ endsOf s0 s) s := by
  refine K.tail h (fun e he => ?_)
  unfold endsOf at he
  obtain ⟨p, -, he⟩ := List.mem_filterMap.mp he
  split at he
  · cases he
  · rename_i hn
    cases he
    refine ⟨rfl, fun hh => ⟨rfl, rfl, fun d => rfl⟩, fun p' hp' => ?_⟩
    simp only [LEv.endsFor, decide_eq_false_iff_not]
    intro he; exact hn ⟨p', hp', he.symm⟩

/-- The work a call spent, appended after its other events, keeps `K`, when
those events began none of the lookups that lived through the call and
count no work of theirs. -/
theorem K.spends {L S A C Q P X : Usize} {m : Nat} {tr ev : List (LEv S)}
    {s0 s : Dns L S A C Q P X} (h0 : K m tr s0) (h : K m (tr ++ ev) s)
    (hev : ∀ hh, (∃ p ∈ live s0.lookups, p.request.handle = hh) → ∀ e ∈ ev,
      e.begins hh = false ∧ e.worksFor hh = false)
    (hcfg : s.config = s0.config) :
    K m (tr ++ ev ++ spendsOf s0 s) s := by
  obtain ⟨hi, xs, hxs⟩ := h
  have hlife : ∀ hh, lifeOf (tr ++ ev ++ spendsOf s0 s) hh = lifeOf (tr ++ ev) hh ++ spendsOf s0 s :=
    fun hh => lifeOf_append_nb _ _ hh (fun e he => (spends_nb (d := ⟨[], 0⟩) s0 s hh e he).1)
  have hrec : ∀ ys hh d t, recordOfServer (tr ++ ev ++ spendsOf s0 s) ys t hh d =
      recordOfServer (tr ++ ev) ys t hh d := by
    intro ys hh d t
    unfold recordOfServer
    rw [hlife, List.filterMap_append, List.filterMap_eq_nil_iff.mpr
      (fun e he => (spends_nb (d := d) s0 s hh e he).2.1), List.append_nil]
  have hwork : ∀ ys hh, workOf (tr ++ ev ++ spendsOf s0 s) ys hh =
      workOf (tr ++ ev) ys hh + (spendsOf s0 s).countP (LEv.worksFor hh) := by
    intro ys hh
    unfold workOf
    rw [hlife, List.countP_append]
    omega
  have hsp : ∀ hh, (spendsOf s0 s).countP (LEv.worksFor hh) =
      if (∃ p' ∈ live s.lookups, p'.request.handle = hh) ∧
        (∃ p ∈ live s0.lookups, p.request.handle = hh) then wst s0 hh - wst s hh else 0 :=
    fun hh => spends_works s0 s hh _ hi.handles
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hi.ext6 (spendsOf s0 s)
    (fun e he p _ => (spends_nb (d := ⟨[], 0⟩) s0 s _ e he).1)
    (fun e he => by
      have := (spends_nb (d := ⟨[], 0⟩) s0 s 0#u64 e he).2.2.1
      cases e <;> simp_all [LEv.isOut, LEv.time?])
  refine ⟨⟨hi.slots, hi.handles, fun p hp => ?_, hi.servers, hi.queries, fun e he t ht => ?_,
    fun ys hys hh d => ?_, fun ys hys p hp j hj hjc t0 ht0 => ?_,
    fun ys hys p hp j hj hjc => ?_, fun ys hys p hp d hd => ?_, hi.sendsCap,
    fun ys hys hh d hnl => ?_, fun ys hys p hp => ?_, fun ys hys hh hnl => ?_, e1, e2, e3, e4, e5,
    e6⟩, xs, hxs⟩
  · rw [lastBegin_append_nb _ _ _ (fun e he => (spends_nb (d := ⟨[], 0⟩) s0 s _ e he).1)]
    refine ⟨(hi.begun p hp).1, ?_⟩
    have h0 : (spendsOf s0 s).any (LEv.endsFor p.request.handle) = false :=
      List.any_eq_false.mpr (fun e he => by
        rw [(spends_nb (d := ⟨[], 0⟩) s0 s p.request.handle e he).2.2.2]; decide)
    unfold endedIn
    rw [hlife, List.any_append, h0, Bool.or_false]
    exact (hi.begun p hp).2
  · rcases List.mem_append.mp he with he | he
    · exact hi.clock e he t ht
    · rw [(spends_nb (d := ⟨[], 0⟩) s0 s 0#u64 e he).2.2.1] at ht; cases ht
  · rw [hrec]; exact hi.backoff ys hys hh d
  · rw [hrec] at ht0; exact hi.armed ys hys p hp j hj hjc t0 ht0
  · rw [hrec]; exact hi.counted ys hys p hp j hj hjc
  · rw [hrec]; exact hi.strays ys hys p hp d hd
  · rw [hrec]; exact hi.capped ys hys hh d hnl
  · rw [hwork, hsp]
    have hw1 := hi.worked ys hys p hp
    split
    · rename_i hc
      obtain ⟨-, p0, hp0, hp0h⟩ := hc
      obtain ⟨hi0, xs0, hxs0⟩ := h0
      have hw0 := hi0.worked xs0 hxs0 p0 hp0
      have hev0 : ev.countP (LEv.worksFor p.request.handle) = 0 :=
        List.countP_eq_zero.mpr (fun e he => by rw [(hev _ ⟨p0, hp0, hp0h⟩ e he).2]; decide)
      have hl0 : workOf (tr ++ ev) ys p.request.handle =
          (lifeOf tr p.request.handle).countP (LEv.worksFor p.request.handle) +
            ys.countP (qIs p.request.handle) := by
        unfold workOf
        rw [lifeOf_append_nb _ _ _ (fun e he => (hev _ ⟨p0, hp0, hp0h⟩ e he).1), List.countP_append,
          hev0, Nat.add_zero]
      have hws0 : wst s0 p.request.handle = xs0.countP (qIs p.request.handle) + p0.remaining.val := by
        unfold wst; rw [qOf_eq hxs0, ← hp0h, remOf_eq s0 hi0.handles p0 hp0]
      have hws : wst s p.request.handle = ys.countP (qIs p.request.handle) + p.remaining.val := by
        unfold wst; rw [qOf_eq hys, remOf_eq s hi.handles p hp]
      rw [hp0h] at hw0
      unfold workOf at hw0
      rw [hl0] at hw1 ⊢
      rw [hws0, hws, hcfg]
      rw [hcfg] at hw1
      omega
    · omega
  · rw [hwork, hsp, ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨⟨p, hp, he⟩, _⟩ => hnl p hp he))]
    exact hi.workCap ys hys hh hnl

/-- An admitted request whose lookup does not live keeps `K`, with its begin
event: no live lookup has its handle. -/
theorem K.begin_dead {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (req : Lookup S) (h : K m tr s)
    (hfree : ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle) :
    K m (tr ++ [.begin req]) s := by
  obtain ⟨hi, xs0, hxs0⟩ := h
  have hnoq : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, qIs req.handle x = false := by
    intro xs hxs x hx
    cases x with
    | Query h' r id q opt =>
      simp only [qIs, decide_eq_false_iff_not]
      rintro rfl
      obtain ⟨z, hz, hzh, -⟩ := hi.queries xs hxs _ _ id q opt hx
      exact hfree z hz hzh
    | _ => rfl
  have hqs : ∀ xs, QueueProofs.Holds s.output xs → ∀ d t,
      xs.filterMap (qsendOf req.handle d t) = [] := by
    intro xs hxs d t
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    have := hnoq xs hxs x hx
    cases x with
    | Query h' r id q opt =>
      cases r with
      | Udp loc rem =>
        simp only [qIs, decide_eq_false_iff_not] at this
        simp [qsendOf, this]
      | Tcp k => rfl
    | _ => rfl
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d t,
      recordOfServer (tr ++ [.begin req]) xs t hh d =
        if hh = req.handle then [] else recordOfServer tr xs t hh d := by
    intro xs hxs hh d t
    unfold recordOfServer
    rw [lifeOf_snoc]
    by_cases hhe : hh = req.handle
    · subst hhe
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [LEv.begins])), hqs xs hxs d t]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [LEv.begins, Ne.symm hhe])),
        List.filterMap_append]
      simp [hhe, bevOf]
  have hwork : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh,
      workOf (tr ++ [.begin req]) xs hh = if hh = req.handle then 0 else workOf tr xs hh := by
    intro xs hxs hh
    unfold workOf
    rw [lifeOf_snoc]
    by_cases hhe : hh = req.handle
    · subst hhe
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [LEv.begins]))]
      simp only [↓reduceIte, List.countP_nil, Nat.zero_add]
      exact List.countP_eq_zero.mpr (fun x hx => by rw [hnoq xs hxs x hx]; decide)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [LEv.begins, Ne.symm hhe]))]
      simp [hhe, List.countP_append, LEv.worksFor, LEv.queryOf, LEv.isSpend]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hi.ext6 [.begin req]
    (fun e he p hp => by simp at he; subst he; simp [LEv.begins, Ne.symm (hfree p hp)])
    (by simp [LEv.isOut])
  refine ⟨⟨hi.slots, hi.handles, fun p hp => ?_, hi.servers, hi.queries, fun e he t ht => ?_,
    fun xs hxs hh d => ?_, fun xs hxs p hp j hj hjc t0 ht0 => ?_,
    fun xs hxs p hp j hj hjc => ?_, fun xs hxs p hp d hd => ?_, hi.sendsCap,
    fun xs hxs hh d hnl => ?_, fun xs hxs p hp => ?_, fun xs hxs hh hnl => ?_, e1, e2, e3, e4, e5,
    e6⟩, xs0, hxs0⟩
  · rw [lastBegin_snoc, endedIn_snoc]
    simp only [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (hfree p hp)))]
    simp [LEv.begins, LEv.endsFor, Ne.symm (hfree p hp), (hi.begun p hp).1, (hi.begun p hp).2]
  · rcases List.mem_append.mp he with he | he
    · exact hi.clock e he t ht
    · simp at he; subst he; cases ht
  · rw [hrec xs hxs]
    split
    · intro k t hk; simp at hk
    · exact hi.backoff xs hxs hh d
  · rw [hrec xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))] at ht0
    exact hi.armed xs hxs p hp j hj hjc t0 ht0
  · rw [hrec xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))]
    exact hi.counted xs hxs p hp j hj hjc
  · rw [hrec xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))]
    exact hi.strays xs hxs p hp d hd
  · rw [hrec xs hxs]
    split
    · simp
    · exact hi.capped xs hxs hh d hnl
  · rw [hwork xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))]
    exact hi.worked xs hxs p hp
  · rw [hwork xs hxs]
    split
    · exact Nat.zero_le _
    · exact hi.workCap xs hxs hh hnl

theorem handle_used {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (req : Lookup S)
    (h : ∃ p ∈ live s.lookups, p.request = req) : ∃ p ∈ live s.lookups, p.request.handle = req.handle := by
  obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, hp, rfl⟩

/-- A `Lookup` input keeps `K`, with the begin event when the engine admitted
the request, and its end when its lookup does not live. -/
theorem lookup_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (out : Option Output) (s' : Dns L S A C Q P X)
    (h : K m tr s) (hS : S.val ≤ 64) (hl : Dns.lookup s req = ok (out, s')) :
    K m (tr ++ beginsOf s req s') s' := by
  have hdead : ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) →
      ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle := fun hn p hp he => hn ⟨p, hp, he⟩
  -- the begin and, when the lookup does not live, its end
  have hboth : ∀ s1 : Dns L S A C Q P X, K m (tr ++ [.begin req]) s1 →
      (∀ p ∈ live s1.lookups, p.request.handle ≠ req.handle) →
      K m (tr ++ (.begin req :: [.ended req.handle])) s1 := by
    intro s1 hk hn
    have := K.tail (ev := [.ended req.handle]) hk (fun e he => by
      simp at he; subst he
      exact ⟨rfl, fun hh => ⟨rfl, rfl, fun d => rfl⟩, fun p hp => by
        simp only [LEv.endsFor, decide_eq_false_iff_not]; exact fun he => hn p hp he.symm⟩)
    simpa using this
  unfold beginsOf
  unfold Dns.lookup at hl
  ok_simp hl
  obtain ⟨b, hb, hl⟩ := hl
  split at hl
  · rw [ok_eq_ok, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    split
    · rename_i hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p, hp, he⟩ => hc.1 ⟨p, hp, he⟩))]
      exact hboth s (K.begin_dead req h (hdead hc.1)) (hdead hc.1)
    · rw [List.append_nil]; exact h
  · rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hfree := handle_free s req.handle h.1.slots hb
    have hnb : ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) :=
      fun ⟨p, hp, he⟩ => hfree p hp he
    ok_simp hl
    obtain ⟨b1, hb1, hl⟩ := hl
    split at hl
    · ok_simp hl
      obtain ⟨s1, hs1, hl⟩ := hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      unfold Dns.admit at hs1
      ok_simp hs1
      obtain ⟨bv, hbv, hs1⟩ := hs1
      have hroom : Dns.lookup_room s = ok true := by rw [hb1]; simp_all
      have henq : ∀ x, Dns.enqueue s x = ok s1 → live s1.lookups = live s.lookups := by
        intro x hx
        unfold Dns.enqueue at hx; ok_simp hx; obtain ⟨res, q2, -, rfl⟩ := hx; rfl
      split at hs1
      · rename_i hvt
        subst hvt
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnb, hroom, hbv⟩)]
        have hK0 := K.begin_dead req h hfree
        split at hs1
        · rename_i hdl
          have hl1 := henq _ hs1
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p, hp, he⟩ => hfree p (hl1 ▸ hp) he))]
          -- RFC 1034 5.2.1: the client's deadline passed before the lookup began
          refine hboth s1 (K.enqueue _ _ rfl hK0 (fun hh why he => ?_) s1 hs1)
            (fun p hp => hfree p (hl1 ▸ hp))
          simp only [Queued.Failed.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine Or.inr ⟨tr ++ [.begin req], List.prefix_refl _, req, by
            rw [lastBegin_snoc]; simp, ?_⟩
          simp only [FailOk]
          scalar_tac
        · rcases begin_inv2 s req h hbv hfree hS s1 hs1 with ⟨hK, p1, hp1, hp1r, -⟩ | rfl
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨p1, hp1, by rw [hp1r]⟩)]
            simpa using hK
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p, hp, he⟩ => hfree p hp he))]
            exact hboth _ hK0 hfree
      · rename_i hvf
        have hbv' : bv = false := by simpa using hvf
        subst hbv'
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, _, hv⟩ => by rw [hbv] at hv; simp at hv)),
          List.append_nil]
        exact K.enqueue _ _ rfl h (fun hh why he => Or.inl (by
          simp only [Queued.Failed.injEq] at he; exact he.2.symm)) s1 hs1
    · rename_i hb1f
      rw [ok_eq_ok, Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      have hb1' : b1 = false := by simpa using hb1f
      subst hb1'
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, hr, _⟩ => by rw [hb1] at hr; simp at hr)),
        List.append_nil]
      exact h

/-- The server a reply's route names, as `route_server` finds it: the
endpoint the route came from. -/
theorem route_server_src {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (hsl : SlotsOk s.lookups)
    (at_ : Usize) (hat : at_.val < s.lookups.count.val) (route : Route) (p : Pending S A)
    (hp : (live s.lookups)[at_.val]? = some p) (slot k : Usize)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hk : reply.Dns.route_server s slot route = ok k) (hkS : k.val < S.val) (hkc : k.val < cntOf p.request) :
    srcOf s route = some (serverOf p.request k.val hkS) := by
  obtain ⟨o, -, -, hsL, hrowAt⟩ := rowAt_slot _ _ hsl at_ slot hat hslot
  have hpe : p = s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL) := by
    rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem] at hp
    exact (Option.some.inj hp).symm
  subst hpe
  have hidx : Array.index_usize s.lookups.rows slot =
      ok (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
      (show slot.val < s.lookups.rows.val.length by rw [s.lookups.rows.property]; exact hsL)]
  unfold reply.Dns.route_server at hk
  rw [hidx, bind_ok] at hk
  have hfrom : ∀ remote, reply.server_at (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)) remote = ok k →
      epOf (((s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.servers.val[k.val]'(by
        rw [(s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.servers.property];
        exact hkS))) = epOf remote := by
    intro remote hr
    obtain ⟨k', hk', -, -, hat'⟩ := DnsEngineTakeReplyServer.server_at_spec _ remote
    rw [hr, ok_eq_ok] at hk'
    subst hk'
    apply hat' hkS
    have : cntOf (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request =
        (if (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.server_count < S
          then (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.server_count
          else S).val := by unfold cntOf; split <;> scalar_tac
    omega
  cases route with
  | Udp loc rem =>
    simp only [srcOf]
    unfold serverOf; rw [hfrom rem hk]
  | Tcp key =>
    obtain ⟨o', ho', hk⟩ := DnsResolverInv.bind_eq_ok.mp hk
    cases o' with
    | none =>
      exfalso
      have := server_count_cnt _ _ hk
      omega
    | some remote =>
      rw [srcOf_remote s key remote ho']
      unfold serverOf; rw [hfrom remote hk]


/-- A `Lookup` input: every live lookup after it was live before, or is the
one it began, with all its work left. -/
theorem lookup_live {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (out : Option Output) (s' : Dns L S A C Q P X)
    (h : K m tr s) (hS : S.val ≤ 64) (hl : Dns.lookup s req = ok (out, s')) :
    s'.config = s.config ∧ ∀ p' ∈ live s'.lookups,
      (∃ p ∈ live s.lookups, p.request.handle = p'.request.handle) ∨
        p'.remaining.val = s.config.work_limit.val := by
  have hsame : ∀ s1 : Dns L S A C Q P X, s1.lookups = s.lookups → s1.config = s.config →
      s1.config = s.config ∧ ∀ p' ∈ live s1.lookups,
        (∃ p ∈ live s.lookups, p.request.handle = p'.request.handle) ∨
          p'.remaining.val = s.config.work_limit.val :=
    fun s1 hl1 hc1 => ⟨hc1, fun p' hp' => Or.inl ⟨p', by rw [← hl1]; exact hp', rfl⟩⟩
  have henq : ∀ x s1, Dns.enqueue s x = ok s1 → s1.lookups = s.lookups ∧ s1.config = s.config := by
    intro x s1 hx
    unfold Dns.enqueue at hx; ok_simp hx; obtain ⟨res, q2, -, rfl⟩ := hx; exact ⟨rfl, rfl⟩
  unfold Dns.lookup at hl
  ok_simp hl
  obtain ⟨b, hb, hl⟩ := hl
  split at hl
  · rw [ok_eq_ok, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    exact hsame s rfl rfl
  · rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hfree := handle_free s req.handle h.1.slots hb
    ok_simp hl
    obtain ⟨b1, hb1, hl⟩ := hl
    split at hl
    · ok_simp hl
      obtain ⟨s1, hs1, hl⟩ := hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      unfold Dns.admit at hs1
      ok_simp hs1
      obtain ⟨bv, hbv, hs1⟩ := hs1
      split at hs1
      · rename_i hvt
        subst hvt
        split at hs1
        · obtain ⟨h1, h2⟩ := henq _ _ hs1; exact hsame s1 h1 h2
        · rcases begin_inv2 s req h hbv hfree hS s1 hs1 with ⟨-, p1, -, -, hlv, hrm⟩ | hss
          · have hc : s1.config = s.config := by
              unfold Dns.begin at hs1
              ok_simp hs1
              obtain ⟨slot, -, hs1⟩ := hs1
              split at hs1
              · ok_simp hs1
                obtain ⟨_, -, _, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hs1
                rfl
              · rw [ok_eq_ok] at hs1; subst hs1; rfl
            refine ⟨hc, fun p' hp' => ?_⟩
            rw [hlv] at hp'
            rcases List.mem_append.mp hp' with hp' | hp'
            · exact Or.inl ⟨p', hp', rfl⟩
            · simp at hp'; subst hp'; exact Or.inr hrm
          · rw [hss]; exact hsame s rfl rfl
      · obtain ⟨h1, h2⟩ := henq _ _ hs1; exact hsame s1 h1 h2
    · rw [ok_eq_ok, Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      exact hsame s rfl rfl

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
    (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m) (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16)
    (hnt : ∀ at_ r msg, c ≠ .take at_ r msg)
    (hdr : (∃ e, c = .step (.Tick e)) ∨ (∃ r msg, c = .reply r msg) → Drained s)
    (hw : (∃ e, c = .step (.Tick e)) → WF tr s)
    (hc : Called inst s c a s') (hcfg : s'.config = s.config) :
    K m (tr ++ eventsOf2 inst s c a s') s' := by
  have hspend : K m tr s' → K m (tr ++ (spendsOf s s' ++ endsOf s s')) s' := fun hk => by
    have := K.ends (s0 := s) (K.spends (ev := []) h (by simpa using hk) (fun _ _ e he => by cases he) hcfg)
    simpa using this
  cases c with
  | take at_ r msg => exact absurd rfl (hnt at_ r msg)
  | reply route msg =>
    cases a with
    | stepped _ => cases hc
    | taken _ => cases hc
    | replied at_ t =>
      obtain ⟨hrl, htake, hnone⟩ := hc
      have hn := drained_noq (hdr (Or.inr ⟨route, msg, rfl⟩))
      by_cases hat : at_.val < s.lookups.count.val
      · obtain ⟨t', -, ht'⟩ := htake hat
        have hlen : at_.val < (live s.lookups).length := by rw [live_length _ h.1.slots]; exact hat
        obtain ⟨p0, hp0⟩ : ∃ p0, (live s.lookups)[at_.val]? = some p0 :=
          ⟨_, List.getElem?_eq_getElem hlen⟩
        have hev : eventsOf2 inst s (.reply route msg : Call S B R) (.replied at_ t) s' =
            [.reply p0.request.handle s.now (srcOf s route) (factsOf inst route msg)] ++
              spendsOf s s' ++ endsOf s s' := by
          simp only [eventsOf2, hp0]
        rw [hev, ← List.append_assoc, ← List.append_assoc]
        have hJ : J m (tr ++ [.reply p0.request.handle s.now (srcOf s route) (factsOf inst route msg)]) s :=
          ⟨Inv2.snoc_reply h.1 hn _ _ _, hn, h.2⟩
        have hS := hi.dims.1
        refine K.ends (K.spends h (K.of_J (take_reply_J inst s at_ route msg hJ
          (replyLast_of_event tr s h.1.slots at_ route p0 hp0 _) hS (fun p hp => ?_)
          (fun p hp slot k hslot hk hkS hkc => route_server_src s h.1.slots at_ hat route p hp slot k
            hslot hk hkS hkc)
          (reply_lookup_att inst s route msg at_ h.1.slots hrl hat) _ ht')) ?_ hcfg)
        · rw [hp0] at hp; cases hp
          rw [lifeOf_snoc, ite_eq_right_of_eq_false _ _ (eq_false (by simp [LEv.begins]))]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        intro hh _ e he
        simp at he; subst he
        simp [LEv.begins, LEv.worksFor, LEv.queryOf, LEv.isSpend]
      · obtain ⟨-, hss⟩ := hnone hat
        have hk := hspend (hss ▸ h)
        rw [hss] at hk ⊢
        have hnil : (live s.lookups)[at_.val]? = none := by
          rw [live_getElem? _ h.1.slots]; simp [hat]
        have hev : eventsOf2 inst s (.reply route msg : Call S B R) (.replied at_ t) s =
            spendsOf s s ++ endsOf s s := by
          simp only [eventsOf2, hnil, List.nil_append]
        rw [hev]; exact hk
  | step input =>
    cases a with
    | taken _ => cases hc
    | replied _ _ => cases hc
    | stepped out =>
      have hst : Dns.step s input = ok (out, s') := hc
      cases input with
      | Lookup req =>
        unfold Dns.step at hst
        have hk := lookup_K s req out s' h hi.dims.1 hst
        have hev : eventsOf2 inst s (.step (.Lookup req) : Call S B R) (.stepped out) s' =
            beginsOf s req s' ++ spendsOf s s' ++ endsOf s s' := rfl
        rw [hev, ← List.append_assoc, ← List.append_assoc]
        refine K.ends (K.spends h hk ?_ hcfg)
        intro hh ⟨p, hp, hph⟩ e he
        unfold beginsOf at he
        split at he
        · rename_i hcnd
          rcases List.mem_cons.mp he with he | he
          · subst he
            refine ⟨?_, by simp [LEv.worksFor, LEv.queryOf, LEv.isSpend]⟩
            simp only [LEv.begins, decide_eq_false_iff_not]
            intro hr; exact hcnd.1 ⟨p, hp, hph.trans hr.symm⟩
          · split at he
            · cases he
            · simp at he; subst he; exact ⟨rfl, rfl⟩
        · cases he
      | Drain =>
        have := drain_K s out s' h hst
        cases out with
        | none => simpa [eventsOf2] using this
        | some o => simpa [eventsOf2] using this
      | Tick e =>
        have hn := drained_noq (hdr (Or.inl ⟨e, rfl⟩))
        have hev : eventsOf2 inst s (.step (.Tick e) : Call S B R) (.stepped out) s' =
            spendsOf s s' ++ endsOf s s' := by
          simp [eventsOf2]
        rw [hev]
        apply hspend
        unfold Dns.step at hst
        ok_simp hst
        obtain ⟨i, -, hst⟩ := hst
        split at hst
        · ok_simp hst
          obtain ⟨s1, hs1, hst⟩ := hst
          simp only [Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst
          exact tick_K s e hi ⟨h.1, hn, h.2⟩ (hw ⟨e, rfl⟩) hm hm0 htw hL s1 hs1
        · rw [ok_eq_ok, Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst; exact h
      | _ =>
        have hev : ∀ (inp : Input S), (∀ req, inp ≠ .Lookup req) → inp ≠ .Drain →
            eventsOf2 inst s (.step inp : Call S B R) (.stepped out) s' = spendsOf s s' ++ endsOf s s' := by
          intro inp h1 h2
          cases inp <;> simp_all [eventsOf2]
        rw [hev _ (by intro _ h; cases h) (by intro h; cases h)]
        apply hspend
        unfold Dns.step at hst
        ok_simp hst
        first
        | (obtain ⟨s1, hs1, hst⟩ := hst
           simp only [Prod.mk.injEq] at hst
           obtain ⟨-, rfl⟩ := hst
           first
           | exact established_K s _ h s1 hs1
           | exact lose_connection_K s _ hi h s1 hs1
           | exact remove_opening_K s _ _ h s1 hs1
           | exact abort_K s _ hi h s1 hs1
           | exact reduce_udp_K s _ _ h s1 hs1
           | exact cancel_K s _ h s1 hs1
           | (unfold Dns.entropy at hs1
              split at hs1 <;> (rw [ok_eq_ok] at hs1; subst hs1; exact h.same rfl rfl rfl)))
        | (simp only [Prod.mk.injEq] at hst
           obtain ⟨-, rfl⟩ := hst
           exact h.same rfl rfl rfl)

end DnsResolverLog
