import DnsAnswerWellformed
import DnsWorld

namespace DnsEngine.PoolCoverage

open Dns (Name RR)
open DnsEngine.Semantics DnsEngine.Authority DnsEngine.AnswerWellformed

theorem exists_equiv {z : Zone} {a b : Name} (he : Dns.Name.Equiv a b) :
    z.exists a = z.exists b := by
  change Name.canon a = Name.canon b at he
  have hs : sameName a z.origin = sameName b z.origin := by
    simp only [sameName, he]
  have hb (n : Name) : below n a = below n b := by
    apply Bool.eq_iff_iff.mpr
    simp only [below_iff, Dns.Name.AtOrBelow, he]
  simp only [Zone.exists, hs, hb]

theorem find_map_equiv {α β : Type} (f : α → β) (p : α → Bool)
    (hp : ∀ a b, f a = f b → p a = p b) :
    ∀ (as bs : List α), as.map f = bs.map f →
      (as.find? p).map f = (bs.find? p).map f := by
  intro as
  induction as with
  | nil => intro bs he; cases bs <;> simp_all
  | cons a as ih =>
    intro bs he
    cases bs with
    | nil => simp at he
    | cons b bs =>
      have hh : f a = f b ∧ as.map f = bs.map f := by simpa using he
      simp only [List.find?_cons, hp a b hh.1]
      split
      · exact congrArg some hh.1
      · exact ih bs hh.2

theorem ancestors_equiv {a b : Name} (he : Dns.Name.Equiv a b) :
    (ancestors a).map Name.canon = (ancestors b).map Name.canon := by
  have hl : a.length = b.length := by
    have := congrArg List.length he
    simpa only [Name.canon, List.length_map] using this
  simp only [ancestors, List.map_map, hl]
  congr 1
  funext i
  change (a.drop i).map Dns.Label.canon = (b.drop i).map Dns.Label.canon
  simpa only [Name.canon, List.map_drop] using congrArg (fun n : Name => n.drop i) he

theorem source_equiv {z : Zone} {a b : Name} (he : Dns.Name.Equiv a b) :
    (z.source a).map Name.canon = (z.source b).map Name.canon := by
  have hex := exists_equiv (z := z) he
  have hf := find_map_equiv Name.canon z.exists
    (fun _ _ h => exists_equiv h) (ancestors a) (ancestors b) (ancestors_equiv he)
  unfold Zone.source
  rw [hex]
  split
  · exact congrArg some he
  · cases ha : (ancestors a).find? z.exists with
    | none =>
      cases hb : (ancestors b).find? z.exists with
      | none => rfl
      | some p => simp [ha, hb] at hf
    | some pa =>
      cases hb : (ancestors b).find? z.exists with
      | none => simp [ha, hb] at hf
      | some pb =>
        have hcanon : Name.Equiv pa pb := by
          change Name.canon pa = Name.canon pb
          simpa [ha, hb] using hf
        have hw : Name.Equiv ([42] :: pa) ([42] :: pb) := by
          simp only [Name.Equiv, Name.canon, List.map_cons] at hcanon ⊢
          rw [hcanon]
        simp only
        rw [exists_equiv hw]
        split
        · exact congrArg some hw
        · rfl

def node (z : Zone) (src owner : Name) (cls : Fin (2^16)) : List RR :=
  (atName z.eligible src cls).map fun r => { r with name := owner }

theorem answerIn_address_node (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first b, b ∈ (answerIn zs qt cls fuel n seen first).answer →
      (b.type.val = 1 ∨ b.type.val = 28) →
      ∃ owner z src, bestZone zs owner cls = some z ∧ z.cutFor owner = none ∧
        z.source owner = some src ∧ b ∈ node z src owner cls ∧
        ∀ r ∈ node z src owner cls, r.type = b.type →
          r ∈ (answerIn zs qt cls fuel n seen first).answer := by
  intro fuel
  induction fuel with
  | zero => intro n seen first b hb ht; cases hb
  | succ fuel ih =>
    intro n seen first b hb ht
    simp only [answerIn] at hb ⊢
    cases hz : bestZone zs n cls with
    | none => simp [hz] at hb
    | some z =>
      simp only [hz] at hb ⊢
      cases hc : z.cutFor n with
      | some cut => simp [hc] at hb
      | none =>
        simp only [hc] at hb ⊢
        cases hs : z.source n with
        | none => simp [hs] at hb
        | some src =>
          simp only [hs] at hb ⊢
          cases hcn : cnameTarget (node z src n cls) with
          | none =>
            dsimp only [node] at hcn
            simp only [hcn] at hb ⊢
            change b ∈ (node z src n cls).filter (fun r => decide (Dns.QuestionSelectsType qt r.type.val)) at hb
            refine ⟨n,z,src,hz,hc,hs,(List.mem_filter.mp hb).1,?_⟩
            intro r hr htype
            change r ∈ (node z src n cls).filter (fun r => decide (Dns.QuestionSelectsType qt r.type.val))
            exact List.mem_filter.mpr ⟨hr, by rw [htype]; exact (List.mem_filter.mp hb).2⟩
          | some target =>
            change cnameTarget ((atName z.eligible src cls).map fun r => {r with name:=n}) = some target at hcn
            simp only [hcn] at hb ⊢
            split at hb
            · rename_i hqt
              simp only [hqt]
              refine ⟨n,z,src,hz,hc,hs,(List.mem_filter.mp hb).1,?_⟩
              intro r hr htype
              change r ∈ (node z src n cls).filter (fun r => decide (Dns.QuestionSelectsType qt r.type.val))
              exact List.mem_filter.mpr ⟨hr, by rw [htype]; exact (List.mem_filter.mp hb).2⟩
            · rename_i hqt
              simp only [hqt]
              split at hb
              · cases hb
              · rename_i hloop
                simp only [hloop]
                rcases List.mem_append.mp hb with hb | hb
                · have hb5 : b.type.val = 5 := by simpa using (List.mem_filter.mp hb).2
                  rcases ht with ht | ht <;> omega
                · obtain ⟨owner,z,src,hz,hc,hs,hn,hall⟩ := ih _ _ _ b hb ht
                  exact ⟨owner,z,src,hz,hc,hs,hn,fun r hr htype =>
                    List.mem_append_right _ (hall r hr htype)⟩

theorem selected_fields {rs : List RR} {n : Name} {cls : Fin (2^16)} {t : Nat}
    (ht : t = 1 ∨ t = 28) {r : RR} (hr : r ∈ selected rs n t cls) :
    Name.Equiv r.name n ∧ r.rclass = cls ∧ r.type.val = t := by
  have hm := (List.mem_filter.mp hr).1
  have hnc : sameName r.name n = true ∧ r.rclass = cls := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using (List.mem_filter.mp hm).2
  have hs : Dns.QuestionSelectsType t r.type.val := by simpa using (List.mem_filter.mp hr).2
  refine ⟨(sameName_iff _ _).mp hnc.1, hnc.2, ?_⟩
  have hst : t = r.type.val := by
    rcases ht with rfl | rfl <;>
      simpa [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] using hs
  exact hst.symm

def addressSet (zs : List Zone) (n : Name) (cls : Fin (2^16)) (type : Nat) : List RR :=
  let auth := match bestZone zs n cls with
    | some z => if z.authoritative n then
        match z.source n with
        | none => []
        | some src => (selected z.eligible src type cls).map fun r => {r with name:=n}
      else []
    | none => []
  if !auth.isEmpty then distinct auth else
    let glue := zs.map fun z =>
      if z.eligible.any (fun ns => ns.type.val == 2 && (z.cutFor ns.name).isSome &&
        match ns.rdata with | .ns target => sameName target n | _ => false)
      then selected z.eligible n type cls else []
    (glue.find? fun set => !set.isEmpty).getD []

theorem addressSet_fields (zs : List Zone) (n : Name) (cls : Fin (2^16))
    (type : Nat) (ht' : type = 1 ∨ type = 28) :
    ∀ r ∈ addressSet zs n cls type,
      Name.Equiv r.name n ∧ r.rclass = cls ∧ r.type.val = type := by
  intro r hr
  let P : RR → Prop := fun r => Name.Equiv r.name n ∧ r.rclass = cls ∧
    r.type.val = type
  have hs {rs : List RR} {r : RR} (hm : r ∈ selected rs n type cls) : P r := by
    obtain ⟨hn,hc,htype⟩ := selected_fields ht' hm
    exact ⟨hn,hc,htype⟩
  let auth : List RR := match bestZone zs n cls with
    | some z => if z.authoritative n then
        match z.source n with
        | none => []
        | some src => (selected z.eligible src type cls).map fun r => {r with name:=n}
      else []
    | none => []
  let glue := zs.map fun z =>
    if z.eligible.any (fun ns => ns.type.val == 2 && (z.cutFor ns.name).isSome &&
      match ns.rdata with | .ns target => sameName target n | _ => false)
    then selected z.eligible n type cls else []
  change r ∈ (if !auth.isEmpty then distinct auth else (glue.find? fun set => !set.isEmpty).getD []) at hr
  by_cases he : (!auth.isEmpty) = true
  · rw [ite_eq_left he] at hr
    have hm := mem_distinct hr
    dsimp [auth] at hm
    split at hm
    · split at hm
      · split at hm
        · cases hm
        · obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
          obtain ⟨_,hc,htype⟩ := selected_fields ht' hs
          exact ⟨rfl,hc,htype⟩
      · cases hm
    · cases hm
  · rw [ite_eq_right he] at hr
    cases hf : glue.find? (fun set => !set.isEmpty) with
    | none => rw [hf] at hr; cases hr
    | some set =>
      rw [hf] at hr
      obtain ⟨z,_,hz⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      rw [←hz] at hr
      split at hr
      · exact hs hr
      · cases hr

theorem localAddresses_fields (zs : List Zone) (n : Name) (cls : Fin (2^16)) :
    ∀ r ∈ localAddresses zs n cls,
      Name.Equiv r.name n ∧ r.rclass = cls ∧ (r.type.val = 1 ∨ r.type.val = 28) := by
  intro r hr
  obtain ⟨type, ht, hr⟩ := List.mem_flatMap.mp hr
  have ht' : type = 1 ∨ type = 28 := by simpa using ht
  obtain ⟨hn,hc,htype⟩ := addressSet_fields zs n cls type ht' r hr
  exact ⟨hn,hc,htype ▸ ht'⟩

theorem atName_equiv (rs : List RR) {a b : Name} (he : Name.Equiv a b)
    (cls : Fin (2^16)) : atName rs a cls = atName rs b cls := by
  change Name.canon a = Name.canon b at he
  simp only [atName, sameName, he]

theorem node_fields {z : Zone} {src owner : Name} {cls : Fin (2^16)} {r : RR}
    (hr : r ∈ node z src owner cls) : r.name = owner ∧ r.rclass = cls := by
  obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hr
  have hp := (List.mem_filter.mp hs).2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨rfl,hp.2⟩

theorem localAddresses_node {zs : List Zone} {n owner src : Name}
    {cls : Fin (2^16)} {z : Zone} (hb : bestZone zs owner cls = some z)
    (hc : z.cutFor owner = none) (hs : z.source owner = some src)
    (he : Name.Equiv n owner) {b : RR} (hn : b ∈ node z src owner cls) {a : RR}
    (ha : a ∈ localAddresses zs n cls) (htype : a.type = b.type) :
    ∃ r ∈ node z src owner cls, r.type = b.type ∧ Dns.SameRR r a := by
  obtain ⟨type,htypes,ha⟩ := List.mem_flatMap.mp ha
  have htypes' : type = 1 ∨ type = 28 := by simpa using htypes
  have hat := (addressSet_fields zs n cls type htypes' a ha).2.2
  have hbt : b.type.val = type := (congrArg Fin.val htype).symm.trans hat
  have hbest : bestZone zs n cls = some z := (World.bestZone_equiv he cls).trans hb
  have haut : z.authoritative n = true := by
    rw [authoritative_equiv he]
    simp [Zone.authoritative, hc, (bestZone_selected hb).2.2]
  have hse := source_equiv (z:=z) he
  rw [hs] at hse
  cases hsrc : z.source n with
  | none => simp [hsrc] at hse
  | some src' =>
    have hsrce : Name.Equiv src' src := by
      change Name.canon src' = Name.canon src
      simpa [hsrc] using hse
    have hset : atName z.eligible src' cls = atName z.eligible src cls :=
      atName_equiv _ hsrce _
    obtain ⟨source,hsource,hbsource⟩ := List.mem_map.mp hn
    have hst : source.type.val = type := by
      rw [←hbt]
      simpa using congrArg (fun r : RR => r.type.val) hbsource
    have hselected : source ∈ selected z.eligible src' type cls := by
      apply List.mem_filter.mpr
      refine ⟨hset ▸ hsource, ?_⟩
      have hselect : Dns.QuestionSelectsType type source.type.val := by
        rw [hst]
        exact Or.inl rfl
      simpa using hselect
    have hnonempty : ((selected z.eligible src' type cls).map
        fun r => {r with name:=n}).isEmpty = false := by
      have hm : {source with name:=n} ∈ (selected z.eligible src' type cls).map
          (fun r => {r with name:=n}) := List.mem_map.mpr ⟨source,hselected,rfl⟩
      simpa using List.ne_nil_of_mem hm
    change a ∈ addressSet zs n cls type at ha
    simp only [addressSet,hbest,haut,hsrc,hnonempty,Bool.not_false,↓reduceIte] at ha
    obtain ⟨source',hsource',rfl⟩ := List.mem_map.mp (mem_distinct ha)
    have hsourceNode : source' ∈ atName z.eligible src cls := by
      rw [←hset]
      exact (List.mem_filter.mp hsource').1
    refine ⟨{source' with name:=owner},List.mem_map.mpr ⟨source',hsourceNode,rfl⟩,htype,?_⟩
    exact ⟨⟨he.symm,rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩

theorem availableAddresses_origin {zs : List Zone} {a : RR} (ha : a ∈ availableAddresses zs) :
    ∃ n cls, a ∈ localAddresses zs n cls := by
  rcases List.mem_append.mp (mem_distinct ha) with ha | ha
  · obtain ⟨z,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨source,_,ha⟩ := List.mem_flatMap.mp ha
    exact ⟨source.name,source.rclass,ha⟩
  · obtain ⟨z,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨source,_,ha⟩ := List.mem_flatMap.mp ha
    cases ht : Dns.additionalTarget source with
    | none => simp [ht] at ha
    | some target => exact ⟨target.1,source.rclass,by simpa only [ht] using ha⟩

theorem answerIn_pool_coverage {zs : List Zone} {qt : Nat} {cls : Fin (2^16)}
    {fuel : Nat} {n : Name} {seen : List Name} {first : Option Bool}
    {a b : RR} (ha : a ∈ availableAddresses zs)
    (hb : b ∈ (answerIn zs qt cls fuel n seen first).answer)
    (hsame : Dns.SameRRSet a b) :
    ∃ x ∈ (answerIn zs qt cls fuel n seen first).answer, Dns.SameRR x a := by
  obtain ⟨localName,localClass,halocal⟩ := availableAddresses_origin ha
  obtain ⟨haname,haclass,hatype⟩ := localAddresses_fields zs localName localClass a halocal
  have hbtype : b.type.val = 1 ∨ b.type.val = 28 := by
    rwa [hsame.2.2.1] at hatype
  obtain ⟨owner,z,src,hbest,hcut,hsource,hnode,hall⟩ :=
    answerIn_address_node zs qt cls fuel n seen first b hb hbtype
  have hbfields := node_fields hnode
  have hc : localClass = cls := haclass.symm.trans (hsame.2.1.trans hbfields.2)
  rw [hc] at halocal
  have he : Name.Equiv localName owner := by
    have hbn : Name.Equiv b.name owner := by rw [hbfields.1]; rfl
    exact haname.symm.trans (hsame.1.trans hbn)
  obtain ⟨x,hx,ht,hxa⟩ := localAddresses_node hbest hcut hsource he hnode halocal hsame.2.2.1
  exact ⟨x,hall x hx ht,hxa⟩

theorem authorityPlan_pool_coverage {zs : List Zone} (hz : ZonesValid zs)
    (fuel : Nat) (qn : Dns.Question) :
    ∀ a ∈ availableAddresses zs, ∀ b ∈ (authorityPlan zs fuel qn).answer,
      Dns.SameRRSet a b → ∃ x ∈ (authorityPlan zs fuel qn).answer, Dns.SameRR x a := by
  unfold authorityPlan
  split
  · intro a ha b hb hsame
    obtain ⟨plan,hp,hb⟩ := List.mem_flatMap.mp (mem_distinct hb)
    obtain ⟨cls,hcls,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,hx,hxa⟩ := answerIn_pool_coverage ha hb hsame
    have hxflat : x ∈ ((zs.map (·.rclass)).eraseDups.map
        (fun cls => answerIn zs qn.qtype.val cls fuel qn.qname [] none)).flatMap (·.answer) :=
      List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨cls,hcls,rfl⟩,hx⟩
    have hload := (answerIn_content hz qn.qtype.val cls fuel qn.qname [] none x hx).1
    obtain ⟨representative,hm,hs⟩ := distinct_covers_sameRR hxflat hload
    exact ⟨representative,hm,sameRR_trans hs hxa⟩
  · intro a ha b hb hsame
    exact answerIn_pool_coverage ha hb hsame

#print axioms authorityPlan_pool_coverage

end DnsEngine.PoolCoverage
