import DnsEngine.Lemmas.Resolver.LogTickBase
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Tick.Expire
import DnsEngine.Effect.Tick.Advance
import DnsEngine.Effect.Tick.Fits
import DnsEngine.Effect.Tick.SourceFor
import DnsEngine.Effect.Tick.UdpWait
import DnsEngine.Effect.Tick.OpenChoice
import DnsEngine.Effect.Tick.TcpConnection
import DnsEngine.Effect.Tick.TcpRoute
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Effect.Lookup.FirstNext
import DnsEngine.Effect.Lookup.AllInRound
import DnsEngine.Effect.Table.Tests

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

theorem K.of_J {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : J m tr s) : K m tr s := ⟨h.inv, h.holds⟩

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
  have run := (DnsEffect.Tick.finish_effect s s' at_ why).mp h'
  refine ⟨?_, run.same .config (by decide), run.same .now (by decide)⟩
  cases run with
  | outside => exact fun x hx => hx
  | failed _ _ _ _ remove _ _ enqueue =>
    obtain ⟨-, hlive⟩ := remove_at_live _ _ _ hsl at_ hat remove
    obtain ⟨_, _, -, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp enqueue
    intro x hx
    simp only at hx; rw [hlive] at hx
    exact List.mem_of_mem_eraseIdx hx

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
  refine inv2_frame h [.dns .now] (by inv2_same) (fun f hf => ?_)
  cases f with
  | backoff => intro xs hxs hh d; simp only [Inv2Fld.holds]; rw [hrec xs hxs]; exact h.backoff xs hxs hh d
  | armed => intro xs hxs p hp j hj hjc t0 ht0; simp only [Inv2Fld.holds] at ht0; rw [hrec xs hxs] at ht0; exact h.armed xs hxs p hp j hj hjc t0 ht0
  | counted => intro xs hxs p hp j hj hjc; simp only [Inv2Fld.holds]; rw [hrec xs hxs]; exact h.counted xs hxs p hp j hj hjc
  | strays => intro xs hxs p hp d' hd; simp only [Inv2Fld.holds]; rw [hrec xs hxs]; exact h.strays xs hxs p hp d' hd
  | capped => intro xs hxs hh d hnl; simp only [Inv2Fld.holds]; rw [hrec xs hxs]; exact h.capped xs hxs hh d hnl
  | countedGe => intro xs hxs p hp j hj hjc; simp only [Inv2Fld.holds]; rw [hrec xs hxs]; exact h.countedGe xs hxs p hp j hj hjc
  | _ => simp [Inv2Fld.Touched, Inv2Fld.reads] at hf

theorem expire_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : J m tr s) (hat : at_.val < s.lookups.count.val)
    (hW : WF tr s) :
    Ok (tick.Dns.expire s at_) (fun r => J m tr r.2 ∧ r.2.now = s.now ∧ WF tr r.2) := by
  rintro ⟨b, s'⟩ h'
  have hdone : ∀ why, (∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) →
      ∀ s1, tick.Dns.finish s at_ why = ok s1 → J m tr s1 ∧ s1.now = s.now ∧ WF tr s1 := by
    intro why hwhy s1 h1
    obtain ⟨hsub, hc, -⟩ := finish_live_sub s at_ _ h.inv.slots hat s1 h1
    refine ⟨finish_J s at_ why h hat hwhy s1 h1, (finish_queue s at_ why h.holds s1 h1).1, ?_⟩
    intro p hp; rw [hc]; exact hW p (hsub p hp)
  match (DnsEffect.Tick.expire_effect s s' at_ b).mp h' with
  | .outside .. => exact ⟨h, rfl, hW⟩
  | .kept .. => exact ⟨h, rfl, hW⟩
  | .timeout (find := find) (read := read) (late := late) (finish := finish) .. =>
    -- RFC 1034 5.2.1: the client's deadline passed
    refine hdone _ (fun p' hp' => ?_) _ finish
    obtain ⟨_, rfl⟩ := rows_index _ _ _ read
    obtain ⟨_, hpl⟩ := livePos_row h.inv.slots ⟨hat, find⟩
    have hpm := List.mem_of_getElem? hpl
    rw [hpl] at hp'; cases hp'
    refine Or.inr ⟨tr, List.prefix_refl tr, ?_⟩
    refine ⟨_, (h.inv.begun _ hpm).1, ?_⟩
    simp only [FailOk]; scalar_tac
  | .exhausted (row := row) (find := find) (read := read) (spent := spent) (finish := finish) .. =>
    -- RFC 1035 7.1: the work counter reached zero
    have hr0 : row.remaining.val = 0 := by rw [spent]; rfl
    refine hdone _ (fun p' hp' => ?_) _ finish
    obtain ⟨_, rfl⟩ := rows_index _ _ _ read
    obtain ⟨_, hpl⟩ := livePos_row h.inv.slots ⟨hat, find⟩
    have hpm := List.mem_of_getElem? hpl
    rw [hpl] at hp'; cases hp'
    refine Or.inr ⟨tr, List.prefix_refl tr, ?_⟩
    refine ⟨_, (h.inv.begun _ hpm).1, ?_⟩
    simp only [FailOk]
    have h1' := hW _ hpm
    obtain ⟨xs, hxs⟩ := h.holds
    have h2 := h.inv.worked xs hxs _ hpm
    unfold workOf at h2
    omega

/-- The walk of `advance` over the lookups keeps `J`, the clock and `WF`. -/
theorem advance_steps_J {m : Nat} {tr : List (LEv S)} {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : DnsEffect.Tick.AdvanceSteps s at_ s') (h : J m tr s) (hw : WF tr s) :
    J m tr s' ∧ s'.now = s.now ∧ WF tr s' := by
  induction steps with
  | done => exact ⟨h, rfl, hw⟩
  | left within expire _ ih =>
    obtain ⟨h1, hn1, hw1⟩ := expire_J _ _ h (by scalar_tac) hw _ expire
    obtain ⟨h2, hn2, hw2⟩ := ih h1 hw1
    exact ⟨h2, hn2.trans hn1, hw2⟩
  | kept within expire _ _ ih =>
    obtain ⟨h1, hn1, hw1⟩ := expire_J _ _ h (by scalar_tac) hw _ expire
    obtain ⟨h2, hn2, hw2⟩ := ih h1 hw1
    exact ⟨h2, hn2.trans hn1, hw2⟩

/-- `advance` from a state with no query queued. -/
theorem advance_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : J m tr s) (hw : WF tr s) :
    Ok (tick.Dns.advance s elapsed) (fun s' => J m tr s' ∧ s.now.val ≤ s'.now.val) := by
  intro s' h'
  match (DnsEffect.Tick.advance_effect s s' elapsed).mp h' with
  | .run (now := now) (s1 := s1) (count := count) (opening := opening) (clock := clock) (walk := walk) .. =>
    have hiv : s.now.val ≤ now.val := by
      have := UScalar.add_equiv s.now elapsed
      rw [clock] at this; simp at this; omega
    have hJ0 : J m tr { s with now := now } :=
      ⟨Inv2.later h.inv h.noq now hiv, h.noq, h.holds⟩
    obtain ⟨hs2, hn2, -⟩ := advance_steps_J walk hJ0 hw
    obtain ⟨hi2, hn, hq⟩ := hs2
    refine ⟨⟨Inv2.frame hi2 hi2.slots rfl rfl (QKeep.same rfl), hn, hq⟩, ?_⟩
    simp only at hn2 ⊢; rw [hn2]; exact hiv

/-- Server `j` is eligible: not removed, with sends left on its transport. -/
private theorem eligibleAt_iff (p : Pending S A) (j : Nat) (retry : U32) :
    DnsEffect.Lookup.eligibleAt p j retry = true ↔
      ¬ RemovedBit p j ∧ sentAt p j p.tcp < retry.val := by
  have hs : (DnsEffect.Lookup.sendsAt p j p.tcp).val = sentAt p j p.tcp := by
    unfold DnsEffect.Lookup.sendsAt sentAt; cases p.tcp <;> rfl
  unfold DnsEffect.Lookup.eligibleAt DnsEffect.Lookup.removedBit
  rw [← hs]
  by_cases hr : RemovedBit p j
  · have hd : decide (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1) = true := decide_eq_true hr
    rw [hd]; simp [hr]
  · have hd : decide (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1) = false := decide_eq_false hr
    rw [hd]; simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
    exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

/-- RFC 1035 7.1: when `first_next` gives the server count, every server of
the lookup is removed or has had the most queries allowed on its transport. -/
theorem no_next_servers {cfg : Config P X} {life : List (LEv S)}
    (p : Pending S A) (hg : RowGood cfg life p) (all_in : Bool) (first : Usize)
    (hall : lookup.all_in_round p cfg.retry_limit = ok all_in)
    (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first)
    (hge : cntOf p.request ≤ first.val) :
    ∀ j, j < cntOf p.request → RemovedBit p j ∨ cfg.retry_limit.val ≤ sentAt p j p.tcp := by
  have hcnt : (DnsEffect.Lookup.serverCount p.request).val = cntOf p.request := by
    rw [DnsEffect.Lookup.serverCount_val]; rfl
  have hfv := (DnsEffect.Lookup.first_next_effect p _ all_in first).mp hfirst
  rw [DnsEffect.Lookup.all_in_round_eq, ok_eq_ok] at hall
  -- no server below the count is next
  have hnone : ∀ j, j < cntOf p.request →
      DnsEffect.Lookup.isNextAt p j cfg.retry_limit all_in = false :=
    fun j hj => DnsEffect.Lookup.not_isNext_before p _ all_in j (by omega)
  -- so none is eligible
  have helig : ∀ j, j < cntOf p.request →
      DnsEffect.Lookup.eligibleAt p j cfg.retry_limit = false := by
    intro j hj
    cases he : DnsEffect.Lookup.eligibleAt p j cfg.retry_limit with
    | false => rfl
    | true =>
      exfalso
      have hn := hnone j hj
      cases hpr : p.preferred with
      | some k =>
        obtain ⟨hk1, hk2, hk3⟩ := hg.pref k hpr
        have hek := (eligibleAt_iff p k.val cfg.retry_limit).mpr ⟨hk2, hk3⟩
        have hn2 := hnone k.val hk1
        simp [DnsEffect.Lookup.isNextAt, hek, hpr] at hn2
      | none =>
        rcases Bool.eq_false_or_eq_true all_in with hai | hai
        · simp [DnsEffect.Lookup.isNextAt, he, hpr, hai] at hn
        · have hnot : DnsEffect.Lookup.allInRound p cfg.retry_limit = false := by rw [hall, hai]
          have hex : ¬ ∀ s < (DnsEffect.Lookup.serverCount p.request).val,
              DnsEffect.Lookup.doneInRound p cfg.retry_limit s = true := by
            intro hall'
            rw [(DnsEffect.Lookup.allInRound_iff p _).mpr hall'] at hnot
            cases hnot
          push Not at hex
          obtain ⟨j', hj', hd⟩ := hex
          have hd' : DnsEffect.Lookup.doneInRound p cfg.retry_limit j' = false := by simpa using hd
          have hn2 := hnone j' (by omega)
          cases he' : DnsEffect.Lookup.eligibleAt p j' cfg.retry_limit <;>
            cases hi' : DnsEffect.Lookup.inRound p j' <;>
            simp [DnsEffect.Lookup.doneInRound, DnsEffect.Lookup.isNextAt, he', hi', hpr,
              hai] at hd' hn2
  intro j hjc
  by_contra hcon
  rw [not_or] at hcon
  have ht := (eligibleAt_iff p j cfg.retry_limit).mpr ⟨hcon.1, by omega⟩
  rw [helig j hjc] at ht
  cases ht

/-- A source that fits is of the server's family. -/
theorem fits_wide (frm remote : Endpoint) (wanted : Address) (h : tick.fits frm remote wanted = ok true) :
    frm.wide = remote.wide :=
  ((DnsEffect.Tick.fits_effect frm remote wanted true).mp h).wide

/-- `tcp_route` picks a live client connection to the chosen server. -/
theorem tcp_route_conn (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id : U16) :
    Ok (tick.Dns.tcp_route self slot all_in id)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize self.lookups.rows slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ connsOf self, c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))) := by
  intro r h srv key hr p hp
  subst hr
  match (DnsEffect.Tick.tcp_route_effect _ _ _ _ _).mp h with
  | .found (read := read) (toward := toward) (conn := conn) .. =>
    rw [hp, ok_eq_ok] at read
    subst read
    obtain ⟨hs, rfl⟩ := DnsEffect.Lib.loopIndex_get toward
    refine ⟨hs, ?_⟩
    match (DnsEffect.Tick.tcp_connection_effect _ _ _ _).mp conn with
    | .found (i := i) (below := below) (read := read') (test := test) .. =>
      obtain ⟨hi, rfl⟩ := DnsEffect.Lib.loopIndex_get read'
      refine ⟨self.connections.val[i.val]'(by rw [self.connections.property]; exact hi), ?_,
        rfl, ?_⟩
      · unfold connsOf
        exact List.mem_iff_getElem.mpr ⟨i.val, by simp; scalar_tac, by simp⟩
      · rw [DnsEffect.Table.clientTo_test] at test
        split at test
        · obtain ⟨b, hb, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff
            (self.connections.val[i.val]'(by rw [self.connections.property]; exact hi)).remote
            (p.request.servers.val[srv.val]'(by rw [p.request.servers.property]; exact hs))
          rw [hb, ok_eq_ok] at test
          exact hiff.mp test
        · rw [ok_eq_ok] at test; cases test

/-- `udp_route` picks one of the lookup's servers whose wait has passed. -/
theorem udp_route_cnt (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) →
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          srv.val < cntOf p.request ∧ lookup.ready p srv self.now = ok true) := by
  intro r h srv route hr p hp
  subst hr
  match (DnsEffect.Tick.udp_route_effect _ _ _ _ _ _).mp h with
  | .found (read := read) (count := count) (below := below) (ready := ready) .. =>
    rw [hp, ok_eq_ok] at read
    subst read
    rw [DnsEffect.Lookup.server_count_eq, ok_eq_ok] at count
    subst count
    refine ⟨?_, ready⟩
    have := DnsEffect.Lookup.serverCount_val p.request
    unfold cntOf; omega

end DnsResolverLog
