import DnsEngine.Lemmas.Resolver.LogTickBase

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

theorem K.of_J {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : J m tr s) : K m tr s := ⟨h.1, h.2.2⟩

theorem finish_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : K m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
    Ok (tick.Dns.finish s at_ why) (K m tr) := by
  intro s' h'
  exact ⟨finish_inv2 s at_ why h.1 hat h.2 hwhy s' h', (finish_queue s at_ why h.2 s' h').2.1⟩

/-- `finish` only takes a lookup away. -/
theorem finish_live_sub (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hsl : SlotsOk s.lookups) (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.finish s at_ why) (fun s' => (∀ p ∈ live s'.lookups, p ∈ live s.lookups) ∧
      s'.config = s.config ∧ s'.now = s.now) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp, i, _hr28⟩ := h'; obtain ⟨_, i1, _, _hr29⟩ := _hr28
    obtain ⟨credits, _, sl, _hr30⟩ := _hr29; obtain ⟨hsl', i2, _, _hr31⟩ := _hr30
    obtain ⟨q, hq, h'⟩ := _hr31
    obtain ⟨hok, hlive⟩ := remove_at_live _ _ _ hsl at_ hat hsl'
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, hpush, rfl⟩ := h'
    refine ⟨fun x hx => ?_, rfl, rfl⟩
    simp only at hx; rw [hlive] at hx
    exact List.mem_of_mem_eraseIdx hx
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨fun x hx => hx, rfl, rfl⟩

theorem FailReason.mono {cfg : Config P X} {tr : List (LEv S)} {h : U64}
    {why : Failure} {n n' : Nat} (hr : FailReason cfg tr h why n) (hn : n ≤ n') :
    FailReason cfg tr h why n' := by
  rcases hr with hb | ⟨pre, hpre, req, ⟨hl, hok⟩⟩
  · exact Or.inl hb
  · refine Or.inr ⟨pre, hpre, req, ⟨hl, ?_⟩⟩
    cases why <;> simp only [FailOk] at hok ⊢ <;> first | exact hok | omega

/-- What every lookup alive at a tick's start shows of its work: its queries
the driver took, its other work and the work it has left reach the limit. -/
def WF (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  ∀ p ∈ live s.lookups, s.config.work_limit.val ≤
    (lifeOf tr p.request.handle).countP (LEv.worksFor p.request.handle) + p.remaining.val

/-- With no query queued, a later clock keeps `Inv2`. -/
theorem Inv2.later {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (hn : NoQ s) (t : U64) (ht : s.now.val ≤ t.val) :
    Inv2 m tr { s with now := t } := by
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d,
      recordOfServer tr xs t.val hh d = recordOfServer tr xs s.now.val hh d := by
    intro xs hxs hh d
    unfold recordOfServer
    rw [qsends_noq _ _ _ xs (hn xs hxs), qsends_noq _ _ _ xs (hn xs hxs)]
  refine {
    slots := h.slots,
    handles := h.handles,
    begun := h.begun,
    servers := h.servers,
    queries := h.queries,
    clock := (fun e he t' ht' => ?_),
    backoff := (fun xs hxs hh d => ?_),
    armed := (fun xs hxs p hp j hj hjc t0 ht0 => ?_),
    counted := (fun xs hxs p hp j hj hjc => ?_),
    strays := (fun xs hxs p hp d' hd => ?_),
    sendsCap := h.sendsCap,
    capped := (fun xs hxs hh d hnl => ?_),
    worked := (fun xs hxs p hp => ?_),
    workCap := (fun xs hxs hh hnl => ?_),
    rowsGood := h.rowsGood,
    countedGe := (fun xs hxs p hp j hj hjc => ?_),
    optOk := h.optOk,
    fails := (fun xs hxs hh why hm => ?_),
    keysOk := h.keysOk,
    tcpGe := h.tcpGe }
  · have := h.clock e he t' ht'; simp only; omega
  · simp only; rw [hrec xs hxs]; exact h.backoff xs hxs hh d
  · simp only at ht0; rw [hrec xs hxs] at ht0; exact h.armed xs hxs p hp j hj hjc t0 ht0
  · simp only; rw [hrec xs hxs]; exact h.counted xs hxs p hp j hj hjc
  · simp only; rw [hrec xs hxs]; exact h.strays xs hxs p hp d' hd
  · simp only; rw [hrec xs hxs]; exact h.capped xs hxs hh d hnl
  · exact h.worked xs hxs p hp
  · exact h.workCap xs hxs hh hnl
  · simp only; rw [hrec xs hxs]; exact h.countedGe xs hxs p hp j hj hjc
  · exact (h.fails xs hxs hh why hm).mono ht

theorem expire_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : J m tr s) (hat : at_.val < s.lookups.count.val)
    (hW : WF tr s) :
    Ok (tick.Dns.expire s at_) (fun r => J m tr r.2 ∧ r.2.now = s.now ∧ WF tr r.2) := by
  intro r h'
  unfold tick.Dns.expire at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  have hWf : ∀ why s1, tick.Dns.finish s at_ why = ok s1 → WF tr s1 := by
    intro why s1 h1
    obtain ⟨hsub, hc, -⟩ := finish_live_sub s at_ _ h.1.slots hat s1 h1
    intro p hp; rw [hc]; exact hW p (hsub p hp)
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, hW⟩
  · ok_simp h'
    obtain ⟨p, hp0, h'⟩ := h'
    obtain ⟨hsL', rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨hsL, hpl⟩ := livePos_row h.1.slots ⟨hat, hslot⟩
    have hpm := List.mem_of_getElem? hpl
    have hbeg := (h.1.begun _ hpm).1
    split at h'
    · -- RFC 1034 5.2.1: the client's deadline passed
      rename_i hdl
      ok_simp h'
      obtain ⟨s1, h1, rfl⟩ := h'
      refine ⟨finish_J s at_ _ h hat (fun p' hp' => ?_) s1 h1, (finish_queue s at_ _ h.2.2 s1 h1).1,
        hWf _ _ h1⟩
      rw [hpl] at hp'; cases hp'
      exact Or.inr ⟨tr, List.prefix_refl tr, _, ⟨hbeg, by simp only [FailOk]; scalar_tac⟩⟩
    · split at h'
      · -- RFC 1035 7.1: the work counter reached zero
        rename_i hdl hex
        ok_simp h'
        obtain ⟨s1, h1, rfl⟩ := h'
        refine ⟨finish_J s at_ _ h hat (fun p' hp' => ?_) s1 h1, (finish_queue s at_ _ h.2.2 s1 h1).1,
          hWf _ _ h1⟩
        rw [hpl] at hp'; cases hp'
        refine Or.inr ⟨tr, List.prefix_refl tr, _, ⟨hbeg, ?_⟩⟩
        simp only [FailOk]
        have hr0 : (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).remaining.val = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
          rw [hex.1]; rfl
        have h1' := hW _ hpm
        obtain ⟨xs, hxs⟩ := h.2.2
        have h2 := h.1.worked xs hxs _ hpm
        unfold workOf at h2
        omega
      · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, hW⟩

theorem advance_loop_J {m : Nat} {tr : List (LEv S)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.advance_loop s at_)
        (fun r => J m tr s → WF tr s →
          ∃ s', J m tr s' ∧ s'.now = s.now ∧ WF tr s' ∧ r = loopFields s') := by
  apply tick.Dns.advance_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => J m tr s → WF tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ WF tr s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r =>
      J m tr s → WF tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ WF tr s' ∧ r = loopFields s')
  · intro f ih s at_ r h hs hw
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      obtain ⟨hs1, hn1, hw1⟩ := expire_J s at_ hs (by scalar_tac) hw _ h1
      split at h
      · obtain ⟨s2, hs2, hn2, _hr27⟩ := ih s1 at_ r h hs1 hw1; obtain ⟨hw2, rfl⟩ := _hr27
        exact ⟨s2, hs2, hn2.trans hn1, ⟨hw2, rfl⟩⟩
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        obtain ⟨s2, hs2, hn2, _hr26⟩ := ih s1 at1 r h hs1 hw1; obtain ⟨hw2, rfl⟩ := _hr26
        exact ⟨s2, hs2, hn2.trans hn1, ⟨hw2, rfl⟩⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl, ⟨hw, rfl⟩⟩

/-- `advance` from a state with no query queued. -/
theorem advance_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : J m tr s) (hw : WF tr s) :
    Ok (tick.Dns.advance s elapsed) (fun s' => J m tr s' ∧ s.now.val ≤ s'.now.val) := by
  intro s' h'
  unfold tick.Dns.advance at h'
  ok_simp h'
  obtain ⟨i, hi, i1, _hr20⟩ := h'; obtain ⟨i2, i3, i4, _hr21⟩ := _hr20; obtain ⟨o, o1, q, _hr22⟩ := _hr21
  obtain ⟨c, a, a1, _hr23⟩ := _hr22; obtain ⟨i5, s0, a2, _hr24⟩ := _hr23
  obtain ⟨a3, hl, i6, _hr25⟩ := _hr24; obtain ⟨a4, -, rfl⟩ := _hr25
  have hiv : s.now.val ≤ i.val := by
    have := UScalar.add_equiv s.now elapsed
    rw [hi] at this; simp at this; omega
  have hJ0 : J m tr { s with now := i } :=
    ⟨Inv2.later h.1 h.2.1 i hiv, h.2.1, h.2.2⟩
  obtain ⟨s2, hs2, hn2, _hr19⟩ := advance_loop_J _ 0#usize _ hl hJ0 hw; obtain ⟨-, he⟩ := _hr19
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, _, _hr15⟩ := he; obtain ⟨_, _, _, _hr16⟩ := _hr15
  obtain ⟨rfl, rfl, rfl, _hr17⟩ := _hr16; obtain ⟨rfl, rfl, _, _hr18⟩ := _hr17; obtain ⟨rfl, -⟩ := _hr18
  refine ⟨?_, by simp only at hn2 ⊢; rw [hn2]; exact hiv⟩
  obtain ⟨hi2, hn, hq⟩ := hs2
  exact ⟨Inv2.frame hi2 hi2.slots rfl rfl (QKeep.same rfl), hn, hq⟩

/-- `first_next_loop` from `srv`: a server below the count it gives is next,
and when it gives the count no server from `srv` on is next. -/
theorem first_next_loop_spec (p : Pending S A) (retry : U32) (all_in : Bool)
    (count : Usize) :
    ∀ (k : Nat) (srv : Usize), srv.val + k = count.val →
      ∀ res, lookup.first_next_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry all_in count srv =
          ok res →
      (res.val < count.val → lookup.is_next p res retry all_in = ok true) ∧
      (count.val ≤ res.val → ∀ j : Usize, srv.val ≤ j.val → j.val < count.val →
        lookup.is_next p j retry all_in = ok false) := by
  intro k
  induction k with
  | zero =>
    intro srv hk res hres
    have hge : ¬ (srv < count) := by scalar_tac
    unfold lookup.first_next_loop at hres
    simp only [hge, ↓reduceIte, ok_eq_ok] at hres
    subst hres
    exact ⟨fun h => absurd h (lt_irrefl _), fun _ j h1 h2 => by omega⟩
  | succ k ih =>
    intro srv hk res hres
    have hlt : srv < count := by scalar_tac
    unfold lookup.first_next_loop at hres
    simp only [hlt, ↓reduceIte] at hres
    obtain ⟨b, his, hres⟩ := bind_eq_ok.mp hres
    cases b with
    | true =>
      simp only [↓reduceIte, ok_eq_ok] at hres; subst hres
      exact ⟨fun _ => his, fun h => absurd h (by scalar_tac)⟩
    | false =>
      obtain ⟨srv1, hsrv1, hv⟩ := usize_add1 srv (by scalar_tac)
      simp only [Bool.false_eq_true, ↓reduceIte, hsrv1, bind_ok] at hres
      obtain ⟨h1, h2⟩ := ih srv1 (by omega) res hres
      refine ⟨h1, fun hc j hj1 hj2 => ?_⟩
      by_cases hj : j.val = srv.val
      · rw [UScalar.eq_of_val_eq hj]; exact his
      · exact h2 hc j (by omega) hj2

/-- `all_in_round_loop` from `srv` is false only for an eligible server from
`srv` on that is not in the round. -/
theorem all_in_round_loop_false (p : Pending S A) (retry : U32) (count : Usize) :
    ∀ (k : Nat) (srv : Usize), srv.val + k = count.val →
      lookup.all_in_round_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry count srv =
          ok false →
      ∃ j : Usize, srv.val ≤ j.val ∧ j.val < count.val ∧ lookup.eligible p j retry = ok true ∧
        lookup.in_round p j = ok false := by
  intro k
  induction k with
  | zero =>
    intro srv hk h
    have hge : ¬ (srv < count) := by scalar_tac
    unfold lookup.all_in_round_loop at h
    simp [hge] at h
  | succ k ih =>
    intro srv hk h
    have hlt : srv < count := by scalar_tac
    unfold lookup.all_in_round_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨be, he, h⟩ := bind_eq_ok.mp h
    obtain ⟨srv1, hsrv1, hv⟩ := usize_add1 srv (by scalar_tac)
    cases be with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hsrv1, bind_ok] at h
      obtain ⟨j, h1, h2, _hr14⟩ := ih srv1 (by omega) h; obtain ⟨h3, h4⟩ := _hr14
      exact ⟨j, by omega, h2, ⟨h3, h4⟩⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨bi, hi, h⟩ := bind_eq_ok.mp h
      cases bi with
      | false => exact ⟨srv, le_refl _, by scalar_tac, ⟨he, hi⟩⟩
      | true =>
        simp only [↓reduceIte, hsrv1, bind_ok] at h
        obtain ⟨j, h1, h2, _hr13⟩ := ih srv1 (by omega) h; obtain ⟨h3, h4⟩ := _hr13
        exact ⟨j, by omega, h2, ⟨h3, h4⟩⟩

theorem sentOn_eq (p : Pending S A) (j : Usize) (t : Bool) :
    DnsEngineRetry.sentOn p j t = sentAt p j.val t := rfl

/-- RFC 1035 7.1: when `first_next` gives the server count, every server of
the lookup is removed or has had the most queries allowed on its transport. -/
theorem no_next_servers {cfg : Config P X} {life : List (LEv S)}
    (p : Pending S A) (hg : RowGood cfg life p) (all_in : Bool) (first : Usize)
    (hall : lookup.all_in_round p cfg.retry_limit = ok all_in)
    (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first)
    (hge : cntOf p.request ≤ first.val) :
    ∀ j, j < cntOf p.request → RemovedBit p j ∨ cfg.retry_limit.val ≤ sentAt p j p.tcp := by
  obtain ⟨c, hc, hcv⟩ := server_count_ok p.request
  unfold lookup.first_next at hfirst
  rw [hc, bind_ok] at hfirst
  obtain ⟨-, hnone⟩ := first_next_loop_spec p _ all_in c c.val 0#usize (by simp) first hfirst
  have hnone' := hnone (by omega)
  -- a server below the count that is eligible
  have helig : ∀ j : Usize, j.val < cntOf p.request → lookup.eligible p j cfg.retry_limit = ok true →
      False := by
    intro j hj he
    have hn := hnone' j (by simp) (by omega)
    unfold lookup.is_next at hn
    rw [he, bind_ok] at hn
    simp only [↓reduceIte] at hn
    cases hpr : p.preferred with
    | some k =>
      obtain ⟨hk1, hk2, hk3⟩ := hg.pref k hpr
      have hkS : k.val < S.val := by
        have : cntOf p.request ≤ S.val := by unfold cntOf; omega
        omega
      have hk' : (UScalar.cast .Usize k : Usize).val = k.val := by scalar_tac
      have hek : lookup.eligible p (UScalar.cast .Usize k) cfg.retry_limit = ok true := by
        rw [DnsEngineRetry.eligible_spec, sentOn_eq, hk', ok_eq_ok, decide_eq_true_eq]
        exact ⟨hk2, hk3⟩
      have hn2 := hnone' (UScalar.cast .Usize k) (by simp) (by omega)
      unfold lookup.is_next at hn2
      rw [hek, bind_ok] at hn2
      simp only [↓reduceIte, hpr, lift, bind_ok, ok_eq_ok, decide_eq_false_iff_not] at hn2
      simp at hn2
    | none =>
      rw [hpr] at hn
      simp only at hn
      cases hai : all_in with
      | true => rw [hai] at hn; simp at hn
      | false =>
        rw [hai] at hall
        unfold lookup.all_in_round at hall
        rw [hc, bind_ok] at hall
        obtain ⟨j', _, hj'c, _hr12⟩ := all_in_round_loop_false p _ c c.val 0#usize (by simp) hall
        obtain ⟨he', hin⟩ := _hr12
        have hn2 := hnone' j' (by simp) hj'c
        unfold lookup.is_next at hn2
        rw [he', bind_ok] at hn2
        simp only [↓reduceIte, hpr, hai, hin, bind_ok, ok_eq_ok] at hn2
        simp at hn2
  intro j hjc
  have hj : j < S.val := by have : cntOf p.request ≤ S.val := by unfold cntOf; omega
                            omega
  set jj : Usize := UScalar.ofNatCore j (by have := S.hBounds; omega) with hjj
  have hjjv : jj.val = j := by simp [hjj]
  have he := DnsEngineRetry.eligible_spec p jj cfg.retry_limit
  by_contra hcon
  rw [not_or] at hcon
  apply helig jj (by omega)
  rw [he, sentOn_eq, hjjv, ok_eq_ok, decide_eq_true_eq]
  exact ⟨fun hb => hcon.1 (by rw [RemovedBit]; exact hb), by omega⟩

/-- A source that fits is of the server's family. -/
theorem fits_wide (frm remote : Endpoint) (wanted : Address) (h : tick.fits frm remote wanted = ok true) :
    frm.wide = remote.wide := by
  unfold tick.fits at h
  by_contra hne
  have : (frm.wide != remote.wide) = true := by simpa using hne
  simp [this] at h

/-- `source_for_loop` from `source`: below the source count when a source
from `source` on is of the server's family. -/
theorem source_for_loop_some (cfg : Config P X) (remote : Endpoint) :
    ∀ (k : Nat) (source : Usize), source.val + k = cfg.source_count.val →
      (∃ k', ∃ hk : k' < P.val, source.val ≤ k' ∧ k' < cfg.source_count.val ∧
        (cfg.sources.val[k']'(by rw [cfg.sources.property]; exact hk)).wide = remote.wide) →
      ∀ r, tick.Config.source_for_loop cfg remote source = ok r → r.val < cfg.source_count.val := by
  intro k
  induction k with
  | zero =>
    intro source hk hex
    obtain ⟨k', _, h1, _hr11⟩ := hex; obtain ⟨h2, -⟩ := _hr11
    omega
  | succ k ih =>
    intro source hk hex r h
    have hlt : source < cfg.source_count := by scalar_tac
    unfold tick.Config.source_for_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨s1, hs1, hv⟩ := usize_add1 source (by scalar_tac)
    obtain ⟨k', hk', h1, _hr10⟩ := hex; obtain ⟨h2, h3⟩ := _hr10
    split at h
    · rename_i hP
      have hPv : source.val < P.val := by scalar_tac
      have hidx : Array.index_usize cfg.sources source =
          ok (cfg.sources.val[source.val]'(by rw [cfg.sources.property]; exact hPv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show source.val < cfg.sources.val.length by rw [cfg.sources.property]; exact hPv)]
      rw [hidx, bind_ok] at h
      split at h
      · rw [ok_eq_ok] at h; subst h; scalar_tac
      · rename_i hne
        rw [hs1, bind_ok] at h
        refine ih s1 (by omega) ⟨k', hk', ?_, ⟨h2, h3⟩⟩ r h
        by_contra hc
        have : k' = source.val := by omega
        subst this
        exact hne h3
    · rename_i hP
      rw [hs1, bind_ok] at h
      refine ih s1 (by omega) ⟨k', hk', ?_, ⟨h2, h3⟩⟩ r h
      by_contra hc
      have : k' = source.val := by omega
      subst this
      exact hP (by scalar_tac)

/-- `udp_wait_loop` gives a time when it had one, or when a next server from
`srv` on has a source of its family. -/
theorem udp_wait_loop_some (p : Pending S A) (cfg : Config P X) (all_in : Bool)
    (count : Usize) (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (srv : Usize) (best : Option U64), srv.val + k = count.val →
      (best.isSome ∨ ∃ j : Usize, srv.val ≤ j.val ∧ j.val < count.val ∧
        lookup.is_next p j cfg.retry_limit all_in = ok true ∧ ∃ hj : j.val < S.val,
        ∀ v, tick.Config.source_for cfg (p.request.servers.val[j.val]'(by
          rw [p.request.servers.property]; exact hj)) = ok v → v.val < cfg.source_count.val) →
      ∀ r, tick.udp_wait_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred
        cfg.work_limit cfg.max_retained cfg.max_lookups cfg.udp_receive
        cfg.udp_minimum cfg.no_history cfg.retry_limit cfg.tcp_wait
        cfg.server_idle cfg.sources cfg.source_count cfg.excluded
        cfg.excluded_count cfg.unicast cfg.unicast_count all_in
        cfg.retry_limit count best srv = ok r → r.isSome := by
  intro k
  induction k with
  | zero =>
    intro srv best hk hex r h
    have hge : ¬ (srv < count) := by scalar_tac
    unfold tick.udp_wait_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    rcases hex with hb | ⟨j, h1, h2, -⟩
    · exact hb
    · omega
  | succ k ih =>
    intro srv best hk hex r h
    have hlt : srv < count := by scalar_tac
    unfold tick.udp_wait_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨srv1, hs1, hv⟩ := usize_add1 srv (by scalar_tac)
    ok_simp h
    obtain ⟨l1, best1, hpr, _hr9⟩ := h; obtain ⟨s1', hs1', h⟩ := _hr9
    rw [hs1, ok_eq_ok] at hs1'
    subst hs1'
    have hSv : srv.val < S.val := by scalar_tac
    have hsS : srv < S := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsS)] at hpr
    obtain ⟨b3, hb3, hpr⟩ := bind_eq_ok.mp hpr
    have hidx : Array.index_usize p.request.servers srv =
        ok (p.request.servers.val[srv.val]'(by rw [p.request.servers.property]; exact hSv)) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
        (show srv.val < p.request.servers.val.length by rw [p.request.servers.property]; exact hSv)]
    have hb3' : lookup.is_next p srv cfg.retry_limit all_in = ok b3 := hb3
    split at hpr
    · rename_i hb
      rw [hidx, bind_ok] at hpr
      obtain ⟨v, hvv, hpr⟩ := bind_eq_ok.mp hpr
      have hvv' : tick.Config.source_for cfg (p.request.servers.val[srv.val]'(by
          rw [p.request.servers.property]; exact hSv)) = ok v := hvv
      obtain ⟨o1, ho1, hpr⟩ := bind_eq_ok.mp hpr
      rw [ok_eq_ok, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      refine ih srv1 _ (by omega) ?_ r h
      split at ho1
      · ok_simp ho1
        obtain ⟨t, _, i19, _hr8⟩ := ho1; obtain ⟨-, rfl⟩ := _hr8
        left; rfl
      · rename_i hge
        rw [ok_eq_ok] at ho1; subst ho1
        rcases hex with hbest | ⟨j, h1, h2, ⟨h3, hj, h4⟩⟩
        · exact Or.inl hbest
        · by_cases hje : j.val = srv.val
          · exfalso
            have hjs : j = srv := UScalar.eq_of_val_eq hje
            subst hjs
            exact hge (by have := h4 v hvv'; scalar_tac)
          · exact Or.inr ⟨j, by omega, h2, ⟨h3, hj, h4⟩⟩
    · rename_i hb
      rw [ok_eq_ok, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      refine ih srv1 _ (by omega) ?_ r h
      rcases hex with hbest | ⟨j, h1, h2, ⟨h3, hj, h4⟩⟩
      · exact Or.inl hbest
      · by_cases hje : j.val = srv.val
        · exfalso
          have hjs : j = srv := UScalar.eq_of_val_eq hje
          subst hjs
          rw [hb3', ok_eq_ok] at h3; exact hb h3
        · exact Or.inr ⟨j, by omega, h2, ⟨h3, hj, h4⟩⟩

/-- `open_choice_loop` gives `Wait` or `Open` when a next server from `srv` on
can be reached from this host. -/
theorem open_choice_loop_some (p : Pending S A) (cfg : Config P X)
    (opening : Array Open C) (opening_count : Usize) (all_in : Bool) (count : Usize)
    (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (srv : Usize), srv.val + k = count.val →
      (∃ j : Usize, srv.val ≤ j.val ∧ j.val < count.val ∧
        lookup.is_next p j cfg.retry_limit all_in = ok true ∧ ∃ hj : j.val < S.val,
        ∀ v, tick.Config.source_to cfg (p.request.servers.val[j.val]'(by
          rw [p.request.servers.property]; exact hj)) (p.request.sources.val[j.val]'(by
          rw [p.request.sources.property]; exact hj)) = ok v →
            v.val < cfg.source_count.val ∧ v.val < P.val) →
      ∀ r, tick.open_choice_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred
        cfg.work_limit cfg.max_retained cfg.max_lookups cfg.udp_receive
        cfg.udp_minimum cfg.no_history cfg.retry_limit cfg.tcp_wait
        cfg.server_idle cfg.sources cfg.source_count cfg.excluded
        cfg.excluded_count cfg.unicast cfg.unicast_count opening opening_count all_in
        cfg.retry_limit count srv = ok r → r ≠ tick.OpenChoice.Nothing := by
  intro k
  induction k with
  | zero =>
    intro srv hk hex
    obtain ⟨j, h1, h2, -⟩ := hex
    omega
  | succ k ih =>
    intro srv hk hex r h
    have hlt : srv < count := by scalar_tac
    have hSv : srv.val < S.val := by scalar_tac
    have hsS : srv < S := by scalar_tac
    obtain ⟨srv1, hs1, hv⟩ := usize_add1 srv (by scalar_tac)
    obtain ⟨j, h1, h2, _hr7⟩ := hex; obtain ⟨h3, hj, h4⟩ := _hr7
    unfold tick.open_choice_loop at h
    simp only [hlt, hsS, ↓reduceIte] at h
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
    have hb3' : lookup.is_next p srv cfg.retry_limit all_in = ok b3 := hb3
    by_cases hje : j.val = srv.val
    · have hjs : j = srv := UScalar.eq_of_val_eq hje
      subst hjs
      rw [hb3', ok_eq_ok] at h3
      subst h3
      simp only [↓reduceIte] at h
      have hidx : Array.index_usize p.request.servers j =
          ok (p.request.servers.val[j.val]'(by rw [p.request.servers.property]; exact hSv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show j.val < p.request.servers.val.length by rw [p.request.servers.property]; exact hSv)]
      have hidx2 : Array.index_usize p.request.sources j =
          ok (p.request.sources.val[j.val]'(by rw [p.request.sources.property]; exact hSv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show j.val < p.request.sources.val.length by rw [p.request.sources.property]; exact hSv)]
      rw [hidx, bind_ok] at h
      obtain ⟨b4, -, h⟩ := bind_eq_ok.mp h
      split at h
      · rw [ok_eq_ok] at h; subst h; intro he; cases he
      · rw [hidx2, bind_ok] at h
        obtain ⟨v, hvv, h⟩ := bind_eq_ok.mp h
        obtain ⟨hv1, hv2⟩ := h4 v hvv
        have hvP : v < P := by scalar_tac
        have hvc : v < cfg.source_count := by scalar_tac
        simp only [hvP, hvc, ↓reduceIte] at h
        obtain ⟨l, -, h⟩ := bind_eq_ok.mp h
        rw [ok_eq_ok] at h; subst h; intro he; cases he
    · have hw : ∃ j : Usize, srv1.val ≤ j.val ∧ j.val < count.val ∧
          lookup.is_next p j cfg.retry_limit all_in = ok true ∧ ∃ hj : j.val < S.val,
          ∀ v, tick.Config.source_to cfg (p.request.servers.val[j.val]'(by
            rw [p.request.servers.property]; exact hj)) (p.request.sources.val[j.val]'(by
            rw [p.request.sources.property]; exact hj)) = ok v →
              v.val < cfg.source_count.val ∧ v.val < P.val := ⟨j, by omega, h2, ⟨h3, hj, h4⟩⟩
      split at h
      · ok_simp h
        obtain ⟨remote, _, b4, _hr6⟩ := h; obtain ⟨-, h⟩ := _hr6
        split at h
        · rw [ok_eq_ok] at h; subst h; intro he; cases he
        · ok_simp h
          obtain ⟨wanted, _, v, _hr5⟩ := h; obtain ⟨-, h⟩ := _hr5
          split at h
          · split at h
            · ok_simp h
              obtain ⟨l, -, rfl⟩ := h
              intro he; cases he
            · ok_simp h
              obtain ⟨s2, hs2, h⟩ := h
              rw [hs1, ok_eq_ok] at hs2; subst hs2
              exact ih srv1 (by omega) hw r h
          · ok_simp h
            obtain ⟨s2, hs2, h⟩ := h
            rw [hs1, ok_eq_ok] at hs2; subst hs2
            exact ih srv1 (by omega) hw r h
      · ok_simp h
        obtain ⟨s2, hs2, h⟩ := h
        rw [hs1, ok_eq_ok] at hs2; subst hs2
        exact ih srv1 (by omega) hw r h

/-- `tcp_connection_loop` gives the key of a live client connection to `remote`. -/
theorem tcp_connection_loop_key (self : Dns L S A C Q P X) (id : U16)
    (remote : Endpoint) :
    ∀ (k : Nat) (at_ : Usize), at_.val + k = self.connection_count.val → ∀ key,
      tick.Dns.tcp_connection_loop self id remote at_ = ok (some key) →
      ∃ c ∈ connsOf self, c.key = key ∧ epOf c.remote = epOf remote := by
  intro k
  induction k with
  | zero =>
    intro at_ hk key h
    have hge : ¬ (at_ < self.connection_count) := by scalar_tac
    unfold tick.Dns.tcp_connection_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    cases h
  | succ k ih =>
    intro at_ hk key h
    have hlt : at_ < self.connection_count := by scalar_tac
    obtain ⟨a1, ha1, hv⟩ := usize_add1 at_ (by scalar_tac)
    unfold tick.Dns.tcp_connection_loop at h
    simp only [hlt, ↓reduceIte] at h
    split at h
    · rename_i hC
      have hCv : at_.val < C.val := by scalar_tac
      have hidx : Array.index_usize self.connections at_ =
          ok (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hCv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show at_.val < self.connections.val.length by rw [self.connections.property]; exact hCv)]
      rw [hidx, bind_ok] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      have hmem : self.connections.val[at_.val]'(by rw [self.connections.property]; exact hCv) ∈
          connsOf self := by
        unfold connsOf
        exact List.mem_iff_getElem.mpr ⟨at_.val, by simp; scalar_tac, by simp⟩
      split at h
      · rename_i hbt
        subst hbt
        obtain ⟨b1, -, h⟩ := bind_eq_ok.mp h
        split at h
        · rw [ok_eq_ok, Option.some.injEq] at h
          subst h
          refine ⟨_, hmem, rfl, ?_⟩
          unfold table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test at hb
          split at hb
          · obtain ⟨r, hr, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff
              (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hCv)).remote remote
            rw [hr, ok_eq_ok] at hb
            exact hiff.mp hb
          · rw [ok_eq_ok] at hb; cases hb
        · rw [ha1, bind_ok] at h
          exact ih a1 (by omega) key h
      · rw [ha1, bind_ok] at h
        exact ih a1 (by omega) key h
    · rw [ha1, bind_ok] at h
      exact ih a1 (by omega) key h

theorem tcp_route_loop_conn (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.tcp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count server)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize a3 slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ (a5.val.take i1), c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))) := by
  apply tick.Dns.tcp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize a3 slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ (a5.val.take i1), c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))))
  · exact Ok.admissible1 (fun _ r => ∀ (srv : Usize) (key : U64), r = some (srv, key) →
      ∀ (p : Pending S A), Array.index_usize a3 slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ (a5.val.take i1), c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs)))
  · intro f ih server r h
    dsimp only at h
    split at h
    · split at h
      · rename_i hlt
        ok_simp h
        obtain ⟨p, hp, b, _hr4⟩ := h; obtain ⟨hb, h⟩ := _hr4
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          ok_simp h
          obtain ⟨e, he, o2, _hr3⟩ := h; obtain ⟨ho2, h⟩ := _hr3
          cases o2 with
          | none =>
            simp only at h
            ok_simp h
            obtain ⟨s1, -, h⟩ := h
            exact ih s1 r h
          | some key0 =>
            simp only at h
            rw [ok_eq_ok] at h; subst h
            intro srv key hr p' hp'
            simp only [Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            rw [hp, ok_eq_ok] at hp'
            subst hp'
            have hsS : server.val < S.val := (UScalar.lt_equiv _ _).mp hlt
            refine ⟨hsS, ?_⟩
            obtain ⟨hsl, rfl⟩ := DnsResolverInv.arr_index _ _ _ he
            obtain ⟨c, hc, hck, hcr⟩ := tcp_connection_loop_key _ id _ i1.val 0#usize (by simp) key0 ho2
            exact ⟨c, hc, hck, hcr⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv key hr; cases hr

/-- `tcp_route` picks a live client connection to the chosen server. -/
theorem tcp_route_conn (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id : U16) :
    Ok (tick.Dns.tcp_route self slot all_in id)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize self.lookups.rows slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ connsOf self, c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))) := by
  intro r h
  unfold tick.Dns.tcp_route at h
  ok_simp h
  obtain ⟨p, _, count, _hr2⟩ := h; obtain ⟨-, h⟩ := _hr2
  exact tcp_route_loop_conn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    0#usize r h

/-- `udp_route` picks one of the lookup's servers whose wait has passed. -/
theorem udp_route_cnt (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) →
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          srv.val < cntOf p.request ∧ lookup.ready p srv self.now = ok true) := by
  intro r h
  unfold tick.Dns.udp_route at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨b1, -, h⟩ := h
    split at h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr
    · ok_simp h
      obtain ⟨p, hp, count, _hr1⟩ := h; obtain ⟨hcount, h⟩ := _hr1
      intro srv route hr p' hp'
      rw [hp, ok_eq_ok] at hp'
      subst hp'
      obtain ⟨h1, h2⟩ := udp_route_loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ 0#usize r h srv route hr
      exact ⟨by rw [← server_count_cnt _ _ hcount]; exact h1, (h2 _ hp).2⟩
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

end DnsResolverLog
