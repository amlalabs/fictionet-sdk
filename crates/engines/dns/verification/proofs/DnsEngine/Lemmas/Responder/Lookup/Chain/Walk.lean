import DnsEngine.Lemmas.Responder.Lookup.Chain.Told
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Effect.Responder.Write.Rcodes

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain
variable {M Z R B O S X : Type}

/-! ## The walk -/

section Walk

variable (MI : responder.Memory M Z R B O S X)

theorem noerror_val : responder.write.NOERROR.val = 0 := DnsEffect.Responder.Write.NOERROR_val
theorem nxdomain_val : responder.write.NXDOMAIN.val = 3 := DnsEffect.Responder.Write.NXDOMAIN_val
theorem yxdomain_val : responder.write.YXDOMAIN.val = 6 := DnsEffect.Responder.Write.YXDOMAIN_val

theorem inz_congr {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q : Dns.Message} {qn : Dns.Question}
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {v w : Dns.Name} (h : InZ Zs q qn zd v)
    (he : Dns.Name.Equiv v w) : InZ Zs q qn zd w :=
  ⟨h.1, h.2.1, DnsResponderLookupNegative.contains_congr he h.2.2.1,
    by obtain ⟨-, -, -, h4⟩ := h; exact fun ⟨hp, ho⟩ => h4 ⟨hp, eqv_trans' he ho⟩⟩

/-- QTYPE neither CNAME nor ANY selects no CNAME. -/
theorem not_selects_cname {qt t : Nat} (h5 : qt ≠ Dns.RRType.cname) (h255 : qt ≠ Dns.RRType.any)
    (ht : t = Dns.RRType.cname) (hs : Dns.QuestionSelectsType qt t) : False := by
  subst ht
  simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.cname, Dns.RRType.mailb, Dns.RRType.mb,
    Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.maila, Dns.RRType.md, Dns.RRType.mf] at *
  omega

/-- RFC 4035 3.1.4.1: for a DS question `qn`, the name `v` is ≡ a cut of a
served zone of the question's class. -/
def AtCut (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (v : Dns.Name) : Prop :=
  qn.qtype.val = 43 ∧ ∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ ∃ c ∈ zd.1.cuts, Dns.Name.Equiv v c

/-- What `Dns.Run.DsAtCutRules` asks of the reply `full` at the name `v`: for
a DS question and every served zone `zd` of its class with a cut `c` ≡ `v`,
NOERROR, AA when `c` is the question's name, every DS RR of `zd` at `c` in
the answer, and without one `zd`'s SOA in the authority section with the
negative TTL. -/
def DsAt (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (full : Dns.Message)
    (v : Dns.Name) : Prop :=
  qn.qtype.val = 43 → ∀ zd ∈ Zs, zd.2.1 = qn.qclass → ∀ c ∈ zd.1.cuts, Dns.Name.Equiv v c →
    full.rcode = Dns.Rcode.noError ∧ (Dns.Name.Equiv qn.qname c → full.header.aa = true) ∧
    (∀ a ∈ zd.2.2, a.rclass = zd.2.1 → a.type.val = 43 → Dns.Name.Equiv a.name c →
      ∃ x ∈ full.answer, Dns.SameRR x a) ∧
    ((¬ ∃ a ∈ zd.2.2, a.rclass = zd.2.1 ∧ a.type.val = 43 ∧ Dns.Name.Equiv a.name c) →
      ∀ s ∈ zd.2.2, s.type.val = Dns.RRType.soa → s.rclass = zd.2.1 → Dns.Name.Equiv s.name zd.1.origin →
        ∃ mn rn ser rf rt ex mi, s.rdata = .soa mn rn ser rf rt ex mi ∧
          ∃ sent ∈ full.authority, Dns.SameRR s sent ∧ sent.ttlRaw.val = min s.ttl (Dns.ttlClamp mi.val))

theorem dsAt_of_not {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question}
    {full : Dns.Message} {v : Dns.Name} (h : ¬ AtCut Zs qn v) : DsAt Zs qn full v :=
  fun h43 zd hzd hzc c hc he => absurd ⟨h43, zd, hzd, ⟨hzc, c, hc, he⟩⟩ h

theorem atCut_congr {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question} {v w : Dns.Name}
    (h : AtCut Zs qn w) (he : Dns.Name.Equiv v w) : AtCut Zs qn v := by
  obtain ⟨h43, zd, hzd, hzc, c, hc, hwc⟩ := h
  exact ⟨h43, zd, hzd, ⟨hzc, c, hc, eqv_trans' he hwc⟩⟩

theorem nocut_snoc {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question} {V : List Dns.Name}
    {m : Dns.Name} (h : ∀ v ∈ V, ¬ AtCut Zs qn v) (hm : ¬ AtCut Zs qn m) : ∀ v ∈ V ++ [m], ¬ AtCut Zs qn v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h v hv
  · rw [List.mem_singleton] at hv; subst hv; exact hm

/-- `x` stands for the followed CNAME `g`: the same owner and the same
target, as DNS compares names. -/
def SameEdge (x g : Dns.RR) : Prop :=
  Dns.Name.Equiv x.name g.name ∧ ∀ t u, x.rdata = .cname t → g.rdata = .cname u → Dns.Name.Equiv t u

/-- The CNAMEs already followed, in traversal order: in the answer, owning
the visited names, a chain from QNAME to the current name, owned by names
DNS tells apart, and standing for every CNAME of the answer (`SameEdge`). -/
structure FollowedChainAt (qn : Dns.Question) (visited : List Dns.Name)
    (answer : List Dns.RR) (current : Dns.Name) (chain : List Dns.RR) : Prop where
  in_answer : ∀ r ∈ chain, r ∈ answer
  covers_visited : ∀ v ∈ visited, ∃ r ∈ chain, Dns.Name.Equiv r.name v
  extends_chain : ∀ tail, Dns.CnameChainFrom qn.qclass current tail →
    Dns.CnameChainFrom qn.qclass qn.qname (chain ++ tail)
  ends_at : chain = [] ∨ ∃ before last target, chain = before ++ [last] ∧
    last.rdata = .cname target ∧ Dns.Name.Equiv target current
  owners_apart : chain.Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name)
  covers_answer : ∀ x ∈ answer, x.type.val = Dns.RRType.cname → ∃ r ∈ chain, SameEdge x r

def FollowedChain (qn : Dns.Question) (visited : List Dns.Name)
    (answer : List Dns.RR) (current : Dns.Name) : Prop :=
  ∃ chain : List Dns.RR, FollowedChainAt qn visited answer current chain

theorem sameEdge_refl (x : Dns.RR) : SameEdge x x :=
  ⟨eqv_refl _, fun t u h1 h2 => by rw [h1] at h2; cases h2; exact eqv_refl _⟩

theorem followedChain_nil (qn : Dns.Question) :
    FollowedChain qn [] [] qn.qname :=
  ⟨[], {
    in_answer := fun _ h => h
    covers_visited := fun _ seen => by cases seen
    extends_chain := fun _ h => h
    ends_at := Or.inl rfl
    owners_apart := List.Pairwise.nil
    covers_answer := fun _ h => by cases h
  }⟩

/-- One more CNAME `edge` followed from the current name, which owns no
CNAME of the answer (the walk's loop check), every new CNAME of the answer
standing for `edge`. -/
theorem followedChain_next {qn : Dns.Question} {visited : List Dns.Name}
    {answer nextAnswer : List Dns.RR} {current target nextName : Dns.Name} {edge : Dns.RR}
    (path : FollowedChain qn visited answer current) (kept : ∀ r ∈ answer, r ∈ nextAnswer)
    (added : edge ∈ nextAnswer) (kind : edge.type.val = Dns.RRType.cname)
    (cls : edge.rclass = qn.qclass) (owner : Dns.Name.Equiv edge.name current)
    (data : edge.rdata = .cname target) (targetName : Dns.Name.Equiv target nextName)
    (fresh : ∀ x ∈ answer, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name current)
    (covered : ∀ x ∈ nextAnswer, x.type.val = Dns.RRType.cname → x ∈ answer ∨ SameEdge x edge) :
    FollowedChain qn (visited ++ [current]) nextAnswer nextName := by
  obtain ⟨chain, hfc⟩ := path
  have members := hfc.in_answer; have owners := hfc.covers_visited
  have extend := hfc.extends_chain; have apart := hfc.owners_apart; have cover := hfc.covers_answer
  have hch0 : Dns.CnameChainFrom qn.qclass qn.qname chain := by
    simpa only [List.append_nil] using extend [] trivial
  have chainCname : ∀ r ∈ chain, r.type.val = Dns.RRType.cname := Dns.Run.cnameChainFrom_cname hch0
  refine ⟨chain ++ [edge], {
    in_answer := ?_, covers_visited := ?_, extends_chain := ?_,
    ends_at := Or.inr ⟨chain, edge, target, ⟨rfl, data, targetName⟩⟩,
    owners_apart := ?_, covers_answer := ?_ }⟩
  · intro r member
    rcases List.mem_append.mp member with h | h
    · exact kept r (members r h)
    · obtain rfl := List.mem_singleton.mp h
      exact added
  · intro v seen
    rcases List.mem_append.mp seen with h | h
    · obtain ⟨r, hr, same⟩ := owners v h
      exact ⟨r, List.mem_append_left _ hr, same⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨edge, List.mem_append_right _ (List.mem_singleton_self _), owner⟩
  · intro tail rest
    have atTarget : Dns.CnameChainFrom qn.qclass target tail := by
      cases tail with
      | nil => trivial
      | cons r tail =>
        have hl := DnsResponderSpec.cnameChainFrom_cons.mp rest
        exact DnsResponderSpec.cnameChainFrom_cons.mpr
          { kind := hl.kind, rclass := hl.rclass, owner := Eq.trans hl.owner (Eq.symm targetName),
            target := hl.target }
    rw [List.append_assoc]
    exact extend (edge :: tail) (DnsResponderSpec.cnameChainFrom_cons.mpr
      { kind := kind, rclass := cls, owner := owner, target := ⟨target, data, atTarget⟩ })
  · refine List.pairwise_append.mpr ⟨apart, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb same
    obtain rfl := List.mem_singleton.mp hb
    exact fresh a (members a ha) (chainCname a ha) (Eq.trans same owner)
  · intro x hx hx5
    rcases covered x hx hx5 with old | hedge
    · obtain ⟨r, hr, hs⟩ := cover x old hx5
      exact ⟨r, List.mem_append_left _ hr, hs⟩
    · exact ⟨edge, List.mem_append_right _ (List.mem_singleton_self _), hedge⟩

theorem followedChain_loop {qn : Dns.Question} {visited : List Dns.Name}
    {answer : List Dns.RR} {current v : Dns.Name}
    (path : FollowedChain qn visited answer current) (seen : v ∈ visited)
    (same : Dns.Name.Equiv v current) :
    Dns.CnameLoopIn qn answer := by
  obtain ⟨chain, hfc⟩ := path
  have members := hfc.in_answer; have owners := hfc.covers_visited
  have extend := hfc.extends_chain; have last := hfc.ends_at
  obtain ⟨r, hr, owner⟩ := owners v seen
  rcases last with empty | ⟨before, last, target, ⟨shape, data, targetName⟩⟩
  · rw [empty] at hr
    cases hr
  · subst chain
    refine ⟨before, last, target, ⟨members, ?_, data, ⟨r, hr, Eq.trans owner (Eq.trans same (Eq.symm targetName))⟩⟩⟩
    simpa only [List.append_nil] using extend [] trivial

/-- One CNAME `g` of a trail from `s`: owned by `s`, of CLASS `cls`, pointing
at a name the rest of the trail (`rest`) starts from. -/
structure TrailLink (cls : Fin (2 ^ 16)) (s : Dns.Name) (g : Dns.RR) (rest : Dns.Name → Prop) : Prop where
  kind : g.type.val = Dns.RRType.cname
  rclass : g.rclass = cls
  owner : Dns.Name.Equiv g.name s
  target : ∃ t, g.rdata = .cname t ∧ rest t

/-- CNAMEs `G` leading from `s` to `m`: each owned by the name the previous
one pointed to (by `s` for the first), the last pointing at `m`. -/
def Trail (cls : Fin (2 ^ 16)) : Dns.Name → List Dns.RR → Dns.Name → Prop
  | s, [], m => Dns.Name.Equiv s m
  | s, g :: gs, m => TrailLink cls s g (fun t => Trail cls t gs m)

theorem trail_cons {cls : Fin (2 ^ 16)} {s m : Dns.Name} {g : Dns.RR} {gs : List Dns.RR} :
    Trail cls s (g :: gs) m ↔ TrailLink cls s g (fun t => Trail cls t gs m) := by
  simp only [Trail]

theorem trail_of_chain {cls : Fin (2 ^ 16)} {m : Dns.Name} (before : List Dns.RR) :
    ∀ {s : Dns.Name} {last : Dns.RR} {target : Dns.Name},
      Dns.CnameChainFrom cls s (before ++ [last]) → last.rdata = .cname target → Dns.Name.Equiv target m →
      Trail cls s (before ++ [last]) m := by
  induction before with
  | nil =>
    intro s last target h hd he
    simp only [List.nil_append] at h ⊢
    have hl := DnsResponderSpec.cnameChainFrom_cons.mp h
    obtain ⟨t, ht, -⟩ := hl.target
    rw [hd] at ht
    cases ht
    exact trail_cons.mpr { kind := hl.kind, rclass := hl.rclass, owner := hl.owner, target := ⟨_, hd, he⟩ }
  | cons b before ih =>
    intro s last target h hd he
    simp only [List.cons_append] at h ⊢
    have hl := DnsResponderSpec.cnameChainFrom_cons.mp h
    obtain ⟨t, ht, hrest⟩ := hl.target
    exact trail_cons.mpr
      { kind := hl.kind, rclass := hl.rclass, owner := hl.owner, target := ⟨t, ht, ih hrest hd he⟩ }

theorem trail_data {cls : Fin (2 ^ 16)} {m : Dns.Name} :
    ∀ {s : Dns.Name} {G : List Dns.RR}, Trail cls s G m → ∀ g ∈ G, ∃ u, g.rdata = .cname u := by
  intro s G
  induction G generalizing s with
  | nil => intro _ g hg; cases hg
  | cons g0 rest ih =>
    intro h g hg
    obtain ⟨t, ht, hrest⟩ := (trail_cons.mp h).target
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨t, ht⟩
    · exact ih hrest g hg

/-- Every CNAME of a trail points at its end or at the owner of a later one. -/
theorem trail_targets {cls : Fin (2 ^ 16)} {m : Dns.Name} :
    ∀ {s : Dns.Name} {G : List Dns.RR}, Trail cls s G m → ∀ g ∈ G, ∀ u, g.rdata = .cname u →
      Dns.Name.Equiv u m ∨ ∃ g' ∈ G.tail, Dns.Name.Equiv u g'.name := by
  intro s G
  induction G generalizing s with
  | nil => intro _ g hg; cases hg
  | cons g0 rest ih =>
    intro h g hg u hu
    obtain ⟨t, ht, hrest⟩ := (trail_cons.mp h).target
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [ht] at hu
      cases hu
      cases rest with
      | nil => exact Or.inl hrest
      | cons g1 rest =>
        exact Or.inr ⟨g1, by simp, eqv_symm (trail_cons.mp hrest).owner⟩
    · rcases ih hrest g hg u hu with h | ⟨g', hg', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨g', List.mem_of_mem_tail hg', h⟩

/-- No CNAME of a trail whose owners DNS tells apart, none of them its end,
points back at its start. -/
theorem trail_avoid {cls : Fin (2 ^ 16)} {s m : Dns.Name} {g0 : Dns.RR} {rest : List Dns.RR}
    (ht : Trail cls s (g0 :: rest) m) (hpw : (g0 :: rest).Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name))
    (hm : ∀ g ∈ g0 :: rest, ¬ Dns.Name.Equiv g.name m) :
    ∀ g ∈ g0 :: rest, ∀ u, g.rdata = .cname u → ¬ Dns.Name.Equiv u s := by
  intro g hg u hu hus
  have h0 : Dns.Name.Equiv g0.name s := (trail_cons.mp ht).owner
  rcases trail_targets ht g hg u hu with h | ⟨g', hg', h⟩
  · exact hm g0 (by simp) (eqv_trans' h0 (eqv_trans' (eqv_symm hus) h))
  · exact List.rel_of_pairwise_cons hpw (show g' ∈ rest from hg') (eqv_trans' h0 (eqv_trans' (eqv_symm hus) h))

/-- The same for CNAMEs that stand for ones of the trail. -/
theorem edge_avoid {cls : Fin (2 ^ 16)} {s m : Dns.Name} {G l : List Dns.RR} (ht : Trail cls s G m)
    (hpw : G.Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name)) (hm : ∀ g ∈ G, ¬ Dns.Name.Equiv g.name m)
    (hcorr : ∀ r ∈ l, ∃ g ∈ G, SameEdge r g) :
    ∀ r ∈ l, ∀ u, r.rdata = .cname u → ¬ Dns.Name.Equiv u s := by
  intro r hr u hu hus
  obtain ⟨g, hg, -, hst⟩ := hcorr r hr
  cases G with
  | nil => cases hg
  | cons g0 rest =>
    obtain ⟨u', hu'⟩ := trail_data ht g hg
    exact trail_avoid ht hpw hm g hg u' hu' (eqv_trans' (eqv_symm (hst u u' hu hu')) hus)

/-- Each RR of a CNAME chain is owned by its start or by the target of a
CNAME of the chain. -/
theorem chain_names {cls : Fin (2 ^ 16)} : ∀ {s : Dns.Name} {l : List Dns.RR}, Dns.CnameChainFrom cls s l →
    ∀ r ∈ l, Dns.Name.Equiv r.name s ∨ ∃ r' ∈ l, ∃ u, r'.rdata = .cname u ∧ Dns.Name.Equiv r.name u := by
  intro s l
  induction l generalizing s with
  | nil => intro _ r hr; cases hr
  | cons r0 l ih =>
    intro h r hr
    have h3 := (DnsResponderSpec.cnameChainFrom_cons.mp h).owner
    obtain ⟨t, ht, hrest⟩ := (DnsResponderSpec.cnameChainFrom_cons.mp h).target
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl h3
    · rcases ih hrest r hr with h | ⟨r', hr', u, ⟨hu, h⟩⟩
      · exact Or.inr ⟨r0, by simp, t, ⟨ht, h⟩⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', u, ⟨hu, h⟩⟩

/-- A CNAME chain from the start of a trail whose owners DNS tells apart,
none of them its end, made of CNAMEs standing for ones of the trail, has no
loop: its last CNAME points at no owner of the chain. -/
theorem trail_free {cls : Fin (2 ^ 16)} {m : Dns.Name} (chain : List Dns.RR) :
    ∀ {s s' : Dns.Name} {G : List Dns.RR} {last : Dns.RR} {t : Dns.Name},
      Trail cls s G m → G.Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name) →
      (∀ g ∈ G, ¬ Dns.Name.Equiv g.name m) → Dns.Name.Equiv s' s →
      Dns.CnameChainFrom cls s' (chain ++ [last]) → (∀ r ∈ chain ++ [last], ∃ g ∈ G, SameEdge r g) →
      last.rdata = .cname t → ∀ r ∈ chain ++ [last], ¬ Dns.Name.Equiv r.name t := by
  induction chain with
  | nil =>
    intro s s' G last t ht hpw hm hs hch hcorr hlt r hr hrt
    have hK := edge_avoid ht hpw hm hcorr
    simp only [List.nil_append] at hch hr
    rw [List.mem_singleton] at hr
    subst hr
    have h3 := (DnsResponderSpec.cnameChainFrom_cons.mp hch).owner
    exact hK r (by simp) t hlt (eqv_trans' (eqv_symm hrt) (eqv_trans' h3 hs))
  | cons c chain ih =>
    intro s s' G last t ht hpw hm hs hch hcorr hlt
    simp only [List.cons_append] at hch hcorr ⊢
    have hK := edge_avoid ht hpw hm hcorr
    have hc3 := (DnsResponderSpec.cnameChainFrom_cons.mp hch).owner
    obtain ⟨t0, hct0, hrest⟩ := (DnsResponderSpec.cnameChainFrom_cons.mp hch).target
    obtain ⟨g, hg, hcg⟩ := hcorr c (by simp)
    cases G with
    | nil => cases hg
    | cons g0 rest =>
      have h0 : Dns.Name.Equiv g0.name s := (trail_cons.mp ht).owner
      have hcs : Dns.Name.Equiv c.name s := eqv_trans' hc3 hs
      have hg0 : g = g0 := by
        rcases List.mem_cons.mp hg with h | h
        · exact h
        · exact absurd (eqv_trans' h0 (eqv_trans' (eqv_symm hcs) hcg.1)) (List.rel_of_pairwise_cons hpw h)
      subst hg0
      obtain ⟨t1, ht1, htr⟩ := (trail_cons.mp ht).target
      have ht01 : Dns.Name.Equiv t0 t1 := hcg.2 t0 t1 hct0 ht1
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun hrt => hK last (by simp) t hlt (eqv_trans' (eqv_symm hrt) hcs)
      · refine ih htr (List.Pairwise.of_cons hpw) (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) ht01 hrest
          ?_ hlt r hr
        intro r' hr'
        obtain ⟨g', hg', hs'⟩ := hcorr r' (List.mem_cons_of_mem _ hr')
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exfalso
          have hrs : Dns.Name.Equiv r'.name s := eqv_trans' hs'.1 h0
          rcases chain_names hrest r' hr' with h | ⟨r'', hr'', u, ⟨hu, h⟩⟩
          · exact hK c (by simp) t0 hct0 (eqv_trans' (eqv_symm h) hrs)
          · exact hK r'' (List.mem_cons_of_mem _ hr'') u hu (eqv_trans' (eqv_symm h) hrs)
        · exact ⟨g', hg', hs'⟩

/-- The answer `final` has no CNAME loop when its CNAMEs are the answer's so
far and the current name owns none of them (the walk's loop check). -/
theorem followedChain_free {qn : Dns.Question} {visited : List Dns.Name} {answer : List Dns.RR}
    {current : Dns.Name} (path : FollowedChain qn visited answer current)
    (fresh : ∀ x ∈ answer, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name current)
    {final : List Dns.RR} (kept : ∀ x ∈ final, x.type.val = Dns.RRType.cname → x ∈ answer) :
    ¬ Dns.CnameLoopIn qn final := by
  rintro ⟨cl, last, t, ⟨hmem, hch, hlt, ⟨r, hr, hrt⟩⟩⟩
  obtain ⟨chain, hfc⟩ := path
  have members := hfc.in_answer; have extend := hfc.extends_chain
  have hend := hfc.ends_at; have apart := hfc.owners_apart; have cover := hfc.covers_answer
  have hcn := Dns.Run.cnameChainFrom_cname hch
  have hcorr : ∀ x ∈ cl ++ [last], ∃ g ∈ chain, SameEdge x g := fun x hx =>
    cover x (kept x (hmem x hx) (hcn x hx)) (hcn x hx)
  rcases hend with rfl | ⟨before, lst, target, ⟨rfl, hd, he⟩⟩
  · obtain ⟨g, hg, -⟩ := hcorr last (by simp)
    cases hg
  · have hch0 : Dns.CnameChainFrom qn.qclass qn.qname (before ++ [lst]) := by
      simpa only [List.append_nil] using extend [] trivial
    have chainCname := Dns.Run.cnameChainFrom_cname hch0
    exact trail_free cl (trail_of_chain before hch0 hd he) apart
      (fun g hg => fresh g (members g hg) (chainCname g hg)) (eqv_refl _) hch hcorr hlt r hr hrt

/-- What holds before each `one_name` call of the walk: the answer `A` so
far, the names `V` visited before the name `m` at `at_`. -/
structure WalkInv (config : responder.Config) (held : List Dns.RR) (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR))
    (q : Dns.Message) (qn : Dns.Question) (V : List Dns.Name) (A : List Dns.RR) (m : Dns.Name) (first : Bool)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) : Prop where
  ainv : DnsResponderLookupNegative.AInv MI config held .Answer A s rp
  zones : (dataOf MI s).zones = Zs
  rcode : rp.rcode = responder.write.NOERROR
  named : DnsResponderLookupNegative.NameIs MI s rp at_ len m
  qtype : rp.qtype.val = qn.qtype.val
  qclass : rp.qclass.val = qn.qclass.val
  fst : first = true → V = [] ∧ Dns.Name.Equiv m qn.qname
  later : first = false → rp.aa = true ∧ ∃ v ∈ V, Dns.Name.Equiv v qn.qname
  settled : ∀ v ∈ V, Settled Zs q qn A v
  told : ∀ x ∈ A, Told Zs q qn A x
  owners : ∀ x ∈ A, x.type.val = Dns.RRType.cname → ∃ v ∈ V, Dns.Name.Equiv x.name v
  targets : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ A,
    x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
      ∃ v ∈ V ++ [m], Dns.Name.Equiv v t
  reach : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
    Dns.AnswerName qn A qn.qclass m
  nocut : ∀ v ∈ V, ¬ AtCut Zs qn v
  later_qtype : first = false → qn.qtype.val ≠ Dns.RRType.cname ∧ qn.qtype.val ≠ Dns.RRType.any
  chain : FollowedChain qn V A m

variable {MI} in
/-- The walk starts at the question's name, with no answer yet. -/
theorem WalkInv.start {config : responder.Config} {held : List Dns.RR} {q : Dns.Message} {qn : Dns.Question}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (ainv : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp) (rcode : rp.rcode = responder.write.NOERROR)
    (named : DnsResponderLookupNegative.NameIs MI s rp at_ len qn.qname) (qtype : rp.qtype.val = qn.qtype.val)
    (qclass : rp.qclass.val = qn.qclass.val) :
    WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp at_ len := {
  ainv, rcode, named, qtype, qclass
  zones := rfl
  fst := fun _ => ⟨rfl, eqv_refl _⟩
  later := nofun
  settled := nofun
  told := nofun
  owners := nofun
  targets := nofun
  reach := fun _ _ => .question qn.qname (eqv_refl _)
  nocut := nofun
  later_qtype := nofun
  chain := followedChain_nil qn }

/-- What the walk from the names `V` gives once the answer completes, the
names `W` visited from there on. -/
def WalkOut (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (qn : Dns.Question)
    (V W : List Dns.Name) (first : Bool) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply)
    (minimalAny : Bool := false) :
    Prop :=
  ∃ L, Built MI s' rp' L ∧ (∀ full : Dns.Message, full.answer = L.an → full.rcode = rp'.rcode.val →
    full.header.aa = rp'.aa →
    (∀ v ∈ V ++ W, ∀ zd, InZ Zs q qn zd v → NameRules zd.1 zd.2.1 zd.2.2 qn full v minimalAny) ∧
    (∀ x ∈ full.answer, Told Zs q qn full.answer x) ∧
    (qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ full.answer,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V ++ W, Dns.Name.Equiv v t) ∧
    (∃ v ∈ V ++ W, Dns.Name.Equiv v qn.qname) ∧
    (first = false → rp'.aa = true) ∧
    (first = true → (∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ zd.1.Contains qn.qname) → rp'.aa = true)) ∧
  (∀ full : Dns.Message, full.answer = L.an → full.authority = L.ns → full.rcode = rp'.rcode.val →
    full.header.aa = rp'.aa → ∀ v ∈ V ++ W, DsAt Zs qn full v) ∧
  (qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L.an →
    rp'.rcode ≠ responder.write.NOERROR)

theorem walkOut_minimalAny {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q : Dns.Message}
    {qn : Dns.Question} {V W : List Dns.Name} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (minimalAny : Bool)
    (h : WalkOut MI Zs q qn V W first s' rp' false) :
    WalkOut MI Zs q qn V W first s' rp' minimalAny := by
  obtain ⟨L, hB, hout, hds, hlp⟩ := h
  refine ⟨L, hB, fun full hfa hfr hfaa => ?_, hds, hlp⟩
  obtain ⟨hr, hrest⟩ := hout full hfa hfr hfaa
  exact ⟨fun v hv zd hin => (hr v hv zd hin).of_full minimalAny, hrest⟩

/-- The RCODE the last name leaves, for the names redirected before it. -/
def LastRc (qn : Dns.Question) (m : Dns.Name) (L : Secs) (first : Bool) (rp' : responder.write.Reply) : Prop :=
  first = true ∨ rp'.rcode = responder.write.NOERROR ∨ rp'.rcode = responder.write.NXDOMAIN ∨
    (rp'.rcode = responder.write.YXDOMAIN ∧ ∃ d2 ∈ L.an, d2.type.val = 39 ∧ d2.rclass = qn.qclass ∧
      Dns.Name.AtOrBelow m d2.name ∧ ¬ Dns.Name.Equiv m d2.name ∧ ∃ t2, d2.rdata = .fields [] [t2] [] ∧
        m.dnameSubstitute d2.name t2 = .yxdomain) ∨
    (rp'.rcode = responder.write.SERVFAIL ∧ Dns.CnameLoopIn qn L.an)

/-- Closing the walk at its last name `m`. -/
theorem walk_close {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {minimalAny : Bool}
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (L : Secs) (hB : Built MI s' rp' L)
    (hA : ∀ x ∈ A, x ∈ L.an)
    (hm : ∀ full : Dns.Message, full.answer = L.an → full.rcode = rp'.rcode.val → full.header.aa = rp'.aa →
      ∀ zd, InZ Zs q qn zd m → NameRules zd.1 zd.2.1 zd.2.2 qn full m minimalAny)
    (htold : ∀ x ∈ L.an, Told Zs q qn L.an x)
    (htar : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ L.an,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V ++ [m], Dns.Name.Equiv v t)
    (hrc : LastRc qn m L first rp')
    (haa : first = false → rp'.aa = true)
    (haa1 : first = true → (∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ zd.1.Contains m) → rp'.aa = true)
    (hds : ∀ full : Dns.Message, full.answer = L.an → full.authority = L.ns → full.rcode = rp'.rcode.val →
      full.header.aa = rp'.aa → DsAt Zs qn full m)
    (hloop : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L.an →
      rp'.rcode ≠ responder.write.NOERROR) :
    WalkOut MI Zs q qn V [m] first s' rp' minimalAny := by
  have hg := hW.ainv.good
  have hZ : ∀ zd ∈ Zs, ∀ r ∈ zd.2.2, r.rclass = zd.2.1 ∧ Dns.Name.AtOrBelow r.name zd.1.origin := by
    intro zd hzd
    rw [← hW.zones] at hzd
    exact (hg.zones zd hzd).in_zone
  refine ⟨L, hB, fun full hfa hfr hfaa => ⟨?_, by rw [hfa]; exact htold, by rw [hfa]; exact htar,
    ⟨?_, haa, fun hf ⟨zd, hzd, hzc, hc⟩ => haa1 hf ⟨zd, hzd, hzc, DnsResponderLookupNegative.contains_congr (eqv_symm (hW.fst hf).2) hc⟩⟩⟩, ⟨fun full hfa hfn hfr hfaa v hv => ?_, hloop⟩⟩
  · intro v hv zd hin
    rcases List.mem_append.mp hv with hv | hv
    · cases hf : first with
      | true => rw [(hW.fst hf).1] at hv; cases hv
      | false =>
        have hrc' : RCok qn full := by
          rcases hrc with h | h | h | ⟨h, d2, hd2, ⟨h39, hcl, hb, ⟨hne, t2, ht2, hsub⟩⟩⟩ | ⟨h, cycle⟩
          · rw [hf] at h; cases h
          · left; rw [hfr, h, noerror_val]; rfl
          · right; left; rw [hfr, h, nxdomain_val]; rfl
          · obtain ⟨notCname, notAny⟩ := hW.later_qtype hf
            exact Or.inr (Or.inr (Or.inl ⟨by rw [hfr, h, yxdomain_val]; rfl, d2, by rw [hfa]; exact hd2, ⟨h39, hcl, m, ⟨answerName_mono (hW.reach notCname notAny) (fun x hx => by rw [hfa]; exact hA x hx), hb, hne, ⟨t2, ht2, hsub⟩⟩⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by rw [hfr, h, DnsEffect.Responder.Write.SERVFAIL_val]; rfl,
              by rw [hfa]; exact cycle⟩))
        exact (settled_rules hZ (hW.settled v hv) zd hin (fun x hx => by rw [hfa]; exact hA x hx) hrc'
          (by rw [hfaa]; exact haa hf)).of_full minimalAny
    · rw [List.mem_singleton] at hv; subst hv
      exact hm full hfa hfr hfaa zd hin
  · cases hf : first with
    | true => exact ⟨m, by simp, (hW.fst hf).2⟩
    | false =>
      obtain ⟨v, hv, hvq⟩ := (hW.later hf).2
      exact ⟨v, List.mem_append_left _ hv, hvq⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact dsAt_of_not (hW.nocut v hv)
    · rw [List.mem_singleton] at hv; subst hv; exact hds full hfa hfn hfr hfaa

/-- A name no zone of the class is at or above is in no zone of the class. -/
theorem not_contained_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize)
    (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.best_zone MI s x a cls = ok none) :
    ∀ zd ∈ (dataOf MI s).zones, zd.2.1.val = cls.val → ¬ zd.1.Contains n := by
  intro zd hzd hcl hc
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
  have hclp : ((zoneRows MI s)[p]'hp).class = cls := by
    apply UScalar.eq_of_val_eq
    simp only [zoneOf, fin16_val] at hcl; exact hcl
  exact DnsResponderLookupReferral.none_of_best_zone MI hlaw hg x a cls n rest hv hx h p hp hp hclp hc.1

/-- A name below a cut of the closest zone is in no zone of the class. -/
theorem not_contained_cut (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize)
    (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {best cut : Usize}
    (h : responder.store.Server.best_zone MI s x a cls = ok (some best))
    (hc : responder.store.Server.cut_of MI s best x a = ok (some cut)) :
    ∀ zd ∈ (dataOf MI s).zones, zd.2.1.val = cls.val → ¬ zd.1.Contains n := by
  intro zd hzd hcl hcn
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
  have hclp : ((zoneRows MI s)[p]'hp).class = cls := by
    apply UScalar.eq_of_val_eq
    simp only [zoneOf, fin16_val] at hcl; exact hcl
  obtain ⟨b, hb, hbv⟩ := DnsResponderLookupNegative.best_of_contains MI hlaw hg hg.zonesNested x a n rest hv hx
    cls p hp hclp hcn
  rw [h, ok.injEq, Option.some.injEq] at hb
  subst hb
  have hbz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none), hbv]; exact hp
  have hbl : best.val < (zoneRows MI s).length := by rw [hbv]; exact hp
  have hc' : (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.Contains n := by
    have e : best.val = p := hbv
    subst e; exact hcn
  have := DnsResponderLookupNegative.cut_none_of_contains MI hlaw hg best hbz x a n rest hv hx hbl hc' hc
  cases this

/-- The name exists in held zone `p` when a row of `p` is owned by it. -/
theorem exists_of_row {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p : Nat) (hp : p < (zoneRows MI s).length) {n : Dns.Name}
    (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y) (hz : ((recordRows MI s)[j]'hj).zone.val = p)
    (hb : Dns.Name.AtOrBelow y.name n) :
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.NameExists (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 n :=
  (DnsResponderLookupNegative.nameExists_iff MI hg p hp n).mpr ⟨j, hj, y, { rr := hy, zone := hz, below := hb }⟩

end Walk


end DnsResponderLookupChain
