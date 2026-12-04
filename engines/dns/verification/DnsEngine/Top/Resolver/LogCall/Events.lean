import DnsEngine.Top.Resolver
import DnsEngine.Step.Resolver.LogReply
import DnsEngine.Step.Resolver.LogTick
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

variable {B : Type} {L S A C Q P X R : Usize}

/-- The peer of a query the driver took: the UDP destination, or the remote
end of the TCP connection it goes on. -/
noncomputable def peerOf (s : Dns L S A C Q P X) : Output → Option Dns.Endpoint
  | .Query _ route _ _ _ => srcOf s route
  | _ => none

/-- The queue's outputs, oldest first. -/
noncomputable def qOf (q : fictionet_core.queue.Queue Queued Q) : List Queued :=
  if h : ∃ xs, QueueProofs.Holds q xs then Classical.choose h else []

theorem qOf_eq {q : fictionet_core.queue.Queue Queued Q} {xs : List Queued}
    (h : QueueProofs.Holds q xs) : qOf q = xs := by
  unfold qOf
  split
  · rename_i hh
    exact QueueProofs.holds_unique _ _ _ (Classical.choose_spec hh) h
  · rename_i hh
    exact absurd ⟨xs, h⟩ hh

/-- The work the lookup with handle `h` has left, or none. -/
noncomputable def remOf (s : Dns L S A C Q P X) (h : U64) : Nat :=
  match (live s.lookups).find? (fun p => decide (p.request.handle = h)) with
  | some p => p.remaining.val
  | none => 0

/-- What the lookup `h` still holds of its work: its queries still queued and
the work it has left. -/
noncomputable def wst (s : Dns L S A C Q P X) (h : U64) : Nat :=
  (qOf s.output).countP (qIs h) + remOf s h

/-- RFC 1035 7.1: the work each lookup that lived through a call spent in it
on actions that are not transmissions, one event per unit. -/
noncomputable def spendsOf (s s' : Dns L S A C Q P X) : List (LEv S) :=
  (live s'.lookups).flatMap fun p' =>
    if ∃ p ∈ live s.lookups, p.request.handle = p'.request.handle then
      List.replicate (wst s p'.request.handle - wst s' p'.request.handle) (.spend p'.request.handle)
    else []

/-- The end of every lookup that lived at the start of a call and not at its end. -/
noncomputable def endsOf (s s' : Dns L S A C Q P X) : List (LEv S) :=
  (live s.lookups).filterMap fun p =>
    if ∃ p' ∈ live s'.lookups, p'.request.handle = p.request.handle then none
    else some (.ended p.request.handle)

/-- A request the engine admits: room for it, and a valid request. -/
def Admits (s : Dns L S A C Q P X) (req : Lookup S) : Prop :=
  Dns.lookup_room s = ok true ∧ lookup.valid req = ok true

/-- What a `Lookup` input shows: the begin of a request the engine admitted,
and its end when its lookup did not live (it timed out at once, or no slot
was free). -/
noncomputable def beginsOf (s : Dns L S A C Q P X) (req : Lookup S)
    (s' : Dns L S A C Q P X) : List (LEv S) :=
  if ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) ∧ Admits s req then
    .begin req :: (if ∃ p ∈ live s'.lookups, p.request.handle = req.handle then []
      else [.ended req.handle])
  else []

/-- What one call shows of the lookups. -/
noncomputable def eventsOf2 (inst : message.Octets B)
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

theorem lifeOf_append_nb (tr ev : List (LEv S)) (h : U64)
    (hev : ∀ e ∈ ev, e.begins h = false) : lifeOf (tr ++ ev) h = lifeOf tr h ++ ev := by
  induction ev using List.reverseRecOn with
  | nil => simp
  | append_singleton ev e ih =>
    rw [← List.append_assoc, lifeOf_snoc, ih (fun x hx => hev x (List.mem_append_left _ hx)),
      ite_eq_right_of_eq_false _ _ (eq_false (by
        rw [hev e (List.mem_append_right _ (List.mem_singleton_self _))]; decide)),
      List.append_assoc]

theorem lastBegin_append_nb (tr ev : List (LEv S)) (h : U64)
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
def LEv.isOut : LEv S → Bool
  | .out .. => true
  | _ => false

/-- Events with no output the driver took and no begin of a live lookup keep
the facts `Inv2` holds for failure reasons. -/
structure Inv2Ext6 (tr ev : List (LEv S)) (s : Dns L S A C Q P X) : Prop where
  rows_good : ∀ p ∈ live s.lookups, RowGood s.config (lifeOf (tr ++ ev) p.request.handle) p
  udp_sends_le : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
    j < cntOf p.request →
      (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤
        sendCount (recordOfServer (tr ++ ev) xs s.now.val p.request.handle (serverOf p.request j hj))
  edns_required : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, p.request.edns = .Required →
    OptAll (lifeOf (tr ++ ev) p.request.handle) p.request.handle ∧
      ∀ r id q opt, Queued.Query p.request.handle r id q opt ∈ xs → opt.isSome
  fail_reason : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh why, Queued.Failed hh why ∈ xs →
    FailReason s.config (tr ++ ev) hh why s.now.val
  conns_distinct : (connsOf s).Pairwise (fun a b => a.key ≠ b.key)
  tcp_sends_le : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
    j < cntOf p.request →
      (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val ≤
        tcpSends (lifeOf (tr ++ ev) p.request.handle) p.request.handle (serverOf p.request j hj) +
          xs.countP (qTcpTo s p.request.handle (serverOf p.request j hj))

theorem Inv2.ext6 {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (ev : List (LEv S))
    (hnb : ∀ e ∈ ev, ∀ p ∈ live s.lookups, e.begins p.request.handle = false)
    (hno : ∀ e ∈ ev, e.isOut = false) :
    Inv2Ext6 tr ev s := by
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
  refine {
    rows_good := fun p hp => ?_,
    udp_sends_le := fun xs hxs p hp j hj hjc => ?_,
    edns_required := fun xs hxs p hp hr => ?_,
    fail_reason := fun xs hxs hh why hm => (h.fails xs hxs hh why hm).extend ev,
    conns_distinct := h.keysOk,
    tcp_sends_le := fun xs hxs p hp j hj hjc => ?_ }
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
theorem Inv2.snoc_reply {m : Nat} {tr : List (LEv S)}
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
  have _hext6 := h.ext6 [.reply hh s.now src fs] (by simp [LEv.begins])
    (by simp [LEv.isOut])
  have e1 := _hext6.rows_good; have e2 := _hext6.udp_sends_le; have e3 := _hext6.edns_required; have e4 := _hext6.fail_reason
  have e5 := _hext6.conns_distinct; have e6 := _hext6.tcp_sends_le
  refine {
    slots := h.slots,
    handles := h.handles,
    begun := (fun p hp => ?_),
    servers := h.servers,
    queries := h.queries,
    clock := (fun e he t ht => ?_),
    backoff := (fun xs hxs h' d => ?_),
    armed := (fun xs hxs p hp j hj hjc t0 ht0 => ?_),
    counted := (fun xs hxs p hp j hj hjc => by rw [hcnt xs hxs]; exact h.counted xs hxs p hp j hj hjc),
    strays := (fun xs hxs p hp d hd => by rw [hcnt xs hxs]; exact h.strays xs hxs p hp d hd),
    sendsCap := h.sendsCap,
    capped := (fun xs hxs h' d hnl => by rw [hcnt xs hxs]; exact h.capped xs hxs h' d hnl),
    worked := (fun xs hxs p hp => by rw [hwk xs hxs]; exact h.worked xs hxs p hp),
    workCap := (fun xs hxs h' hnl => by rw [hwk xs hxs]; exact h.workCap xs hxs h' hnl),
    rowsGood := e1,
    countedGe := e2,
    optOk := e3,
    fails := e4,
    keysOk := e5,
    tcpGe := e6 }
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
theorem drain_K {m : Nat} {tr : List (LEv S)}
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
            obtain ⟨rfl, rfl, rfl, _hr4⟩ := ho; obtain ⟨rfl, rfl⟩ := _hr4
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
    refine ⟨{
      slots := h.1.slots,
      handles := h.1.handles,
      begun := (fun p hp => ?_),
      servers := h.1.servers,
      queries := (fun ys hys hh route id qq opt hm => ?_),
      clock := (fun e he t ht => ?_),
      backoff := (fun ys hys hh d => ?_),
      armed := (fun ys hys p hp j hj hjc t0 ht0 => ?_),
      counted := (fun ys hys p hp j hj hjc => ?_),
      strays := (fun ys hys p hp d hd => ?_),
      sendsCap := h.1.sendsCap,
      capped := (fun ys hys hh d hnl => ?_),
      worked := (fun ys hys p hp => ?_),
      workCap := (fun ys hys hh hnl => ?_),
      rowsGood := hRG,
      countedGe := hCG,
      optOk := hOpt,
      fails := (fun ys hys hh why hm => (h.1.fails _ hxs hh why (by
        rw [hrest ys hys] at hm; exact List.mem_cons_of_mem _ hm)).extend _),
      keysOk := h.1.keysOk,
      tcpGe := hTcp }, _, hh'⟩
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
theorem replyLast_of_event (tr : List (LEv S)) (s : Dns L S A C Q P X)
    (hsl : SlotsOk s.lookups) (at_ : Usize) (route : Route) (p0 : Pending S A)
    (hp0 : (live s.lookups)[at_.val]? = some p0) (fs : ReplyFacts) :
    ReplyLast (tr ++ [.reply p0.request.handle s.now (srcOf s route) fs]) s at_ route := by
  intro p hp slot k hslot hrs hk hkc
  rw [hp0] at hp; cases hp
  have hat : at_.val < s.lookups.count.val := by
    have := (List.getElem?_eq_some_iff.mp hp0).1; rw [live_length _ hsl] at this; exact this
  obtain ⟨o, _, _, _hr3⟩ := rowAt_slot _ _ hsl at_ slot hat hslot; obtain ⟨hsL, hrowAt⟩ := _hr3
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
      obtain ⟨k', hk', _, _hr2⟩ := DnsEngineTakeReplyServer.server_at_spec p0 rem
      obtain ⟨-, hat'⟩ := _hr2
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
        obtain ⟨k', hk', _, _hr1⟩ := DnsEngineTakeReplyServer.server_at_spec p0 remote
        obtain ⟨-, hat'⟩ := _hr1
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


end DnsResolverLog
