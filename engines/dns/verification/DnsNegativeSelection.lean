import DnsAnswerData
import DnsAnswerWellformed

namespace DnsEngine.NegativeSelection

open Dns (Name RR Message)
open DnsEngine.Semantics DnsEngine.Authority DnsEngine.AnswerWellformed

/-- The exact CNAME traversal made by the selector. Node owners use the
current query spelling, including when the data came from a wildcard. -/
inductive Path (answer : List RR) (cls : Fin (2^16)) : Name → Name → Prop
  | refl (n : Name) : Path answer cls n n
  | step (r : RR) (target terminal : Name) : r ∈ answer → r.rclass = cls →
      r.type.val = 5 → r.rdata = .cname target →
      Path answer cls target terminal → Path answer cls r.name terminal

theorem Path.mono {as bs : List RR} {cls : Fin (2^16)} {n terminal : Name}
    (h : Path as cls n terminal) (hm : ∀ r ∈ as, r ∈ bs) : Path bs cls n terminal := by
  induction h with
  | refl n => exact .refl n
  | step r target terminal hr hc ht hd _ ih => exact .step r target terminal (hm r hr) hc ht hd ih

theorem Path.answerName {as : List RR} {cls : Fin (2^16)} {n terminal : Name}
    (h : Path as cls n terminal) (q : Dns.Question)
    (hn : Dns.AnswerName q as cls n) : Dns.AnswerName q as cls terminal := by
  induction h with
  | refl _ => exact hn
  | step r target terminal hr hc ht hd _ ih =>
    exact ih (Dns.AnswerName.cname r target hr hc ht hd hn)

def Node (z : Zone) (src owner : Name) (cls : Fin (2^16)) : List RR :=
  (atName z.eligible src cls).map fun r => {r with name:=owner}

def SelectedData (z : Zone) (src owner : Name) (qt : Nat) (cls : Fin (2^16)) : List RR :=
  (Node z src owner cls).filter fun r => decide (Dns.QuestionSelectsType qt r.type.val)

def AllCnames (rs : List RR) : Prop := ∀ r ∈ rs, r.type.val = 5

def NegativeCause (z : Zone) (qt : Nat) (cls : Fin (2^16)) (n : Name) : Prop :=
  z.source n = none ∨ ∃ src, z.source n = some src ∧
    cnameTarget (Node z src n cls) = none ∧ SelectedData z src n qt cls = []

/-- Each alternative names the actual terminal operation. The negative
alternative includes its independently checked protocol contract. Empty
authority alone never certifies successful resolution. -/
def TerminalCaseFor (zs : List Zone) (qt : Nat) (cls : Fin (2^16))
    (terminal : Name) (p reply : AnswerPlan) : Prop :=
  p.rcode = 2 ∨
  (bestZone zs terminal cls = none ∧ p.authority = [] ∧ AllCnames p.answer) ∨
  (∃ z cut, bestZone zs terminal cls = some z ∧ z.cutFor terminal = some cut ∧
    p.authority = selected z.eligible cut 2 cls ∧ AllCnames p.answer) ∨
  (∃ z src, bestZone zs terminal cls = some z ∧ z.cutFor terminal = none ∧
    z.source terminal = some src ∧ SelectedData z src terminal qt cls ≠ [] ∧
    (∀ r ∈ SelectedData z src terminal qt cls, r ∈ p.answer) ∧ p.authority = []) ∨
  (∃ z ∈ zs, bestZone zs terminal cls = some z ∧ z.cutFor terminal = none ∧
    NegativeCause z qt cls terminal ∧ p.authority = negativeSoa z ∧ AllCnames p.answer ∧
    ∀ cfg q, Dns.NegativeSoaTtl (protocolZone z) z.records q (responseMessage cfg q reply))

abbrev TerminalCase (zs : List Zone) (qt : Nat) (cls : Fin (2^16))
    (terminal : Name) (p : AnswerPlan) : Prop := TerminalCaseFor zs qt cls terminal p p

def Outcome (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) (n : Name) (p : AnswerPlan) : Prop :=
  ∃ terminal, Path p.answer cls n terminal ∧ TerminalCase zs qt cls terminal p

theorem prepend_outcome {zs : List Zone} (hz : ZonesValid zs) {qt : Nat} {cls : Fin (2^16)}
    {target : Name} {p : AnswerPlan} (ho : Outcome zs qt cls target p)
    (chain : List RR) (hp : AllCnames chain) {r : RR}
    (hr : r ∈ chain) (hc : r.rclass = cls) (ht : r.type.val = 5)
    (hd : r.rdata = .cname target) :
    Outcome zs qt cls r.name {p with answer:=chain ++ p.answer} := by
  obtain ⟨terminal,hpath,hcase⟩ := ho
  refine ⟨terminal,.step r target terminal (List.mem_append_left _ hr) hc ht hd
    (hpath.mono fun _ h => List.mem_append_right _ h),?_⟩
  have happ {rs} (h : AllCnames rs) : AllCnames (chain ++ rs) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hp r hr
    · exact h r hr
  rcases hcase with hf | hext | href | hpos | hneg
  · exact Or.inl hf
  · exact Or.inr (Or.inl ⟨hext.1,hext.2.1,happ hext.2.2⟩)
  · obtain ⟨z,cut,hb,hcut,ha,hn⟩ := href
    exact Or.inr (Or.inr (Or.inl ⟨z,cut,hb,hcut,ha,happ hn⟩))
  · obtain ⟨z,src,hb,hcut,hs,hne,hall,ha⟩ := hpos
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨z,src,hb,hcut,hs,hne,fun r hr => List.mem_append_right _ (hall r hr),ha⟩)))
  · obtain ⟨z,hzm,hb,hcut,hcause,ha,hn,_⟩ := hneg
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨z,hzm,hb,hcut,hcause,ha,happ hn,
        fun cfg q => negative_response_contract (hz.1 z hzm) cfg q _ ha⟩)))

theorem answerIn_outcome {zs : List Zone} (hz : ZonesValid zs) (qt : Nat)
    (cls : Fin (2^16)) : ∀ fuel n seen first,
      Outcome zs qt cls n (answerIn zs qt cls fuel n seen first) := by
  intro fuel
  induction fuel with
  | zero => intro n seen first; exact ⟨n,.refl n,Or.inl rfl⟩
  | succ fuel ih =>
    intro n seen first
    simp only [answerIn]
    cases hb : bestZone zs n cls with
    | none =>
      simp only
      exact ⟨n,.refl n,Or.inr (Or.inl ⟨hb,rfl,by intro r hr; cases hr⟩)⟩
    | some z =>
      have hzm := bestZone_mem hb
      have hzv := hz.1 z hzm
      simp only
      cases hc : z.cutFor n with
      | some cut =>
        simp only
        exact ⟨n,.refl n,Or.inr (Or.inr (Or.inl
          ⟨z,cut,hb,hc,rfl,by intro r hr; cases hr⟩))⟩
      | none =>
        simp only
        have neg (p : AnswerPlan) (ha : p.authority = negativeSoa z)
            (hempty : p.answer = []) (hneg : NegativeCause z qt cls n) : Outcome zs qt cls n p := by
          exact ⟨n,.refl n,Or.inr (Or.inr (Or.inr (Or.inr
            ⟨z,hzm,hb,hc,hneg,ha,(by intro r hr; rw [hempty] at hr; cases hr),
              fun cfg q => negative_response_contract hzv cfg q p ha⟩)))⟩
        cases hs : z.source n with
        | none => simp only; exact neg _ rfl rfl (Or.inl hs)
        | some src =>
          simp only
          cases hcn : cnameTarget (Node z src n cls) with
          | none =>
            dsimp only [Node] at hcn
            simp only [hcn]
            by_cases he : (SelectedData z src n qt cls).isEmpty = true
            · apply neg
              · change (if (SelectedData z src n qt cls).isEmpty then negativeSoa z else []) = negativeSoa z
                rw [he]; rfl
              · exact List.isEmpty_iff.mp he
              · exact Or.inr ⟨src,hs,hcn,List.isEmpty_iff.mp he⟩
            · refine ⟨n,.refl n,Or.inr (Or.inr (Or.inr (Or.inl
                ⟨z,src,hb,hc,hs,?_,fun _ h => h,?_⟩)))⟩
              · intro hempty; apply he; rw [hempty]; rfl
              · change (if (SelectedData z src n qt cls).isEmpty then negativeSoa z else []) = []
                rw [ite_eq_right he]
          | some target =>
            have hnode := cnameTarget_witness hcn
            dsimp only [Node] at hcn
            simp only [hcn]
            split
            · rename_i hqt
              obtain ⟨r,hr,_,hrt⟩ := hnode
              have hselect : Dns.QuestionSelectsType qt r.type.val := by
                have hq : qt = 5 ∨ qt = 255 := by simpa using hqt
                rcases hq with rfl | rfl <;> simp [Dns.QuestionSelectsType,hrt,Dns.RRType.any]
              have hmem : r ∈ SelectedData z src n qt cls := List.mem_filter.mpr ⟨hr,by simpa using hselect⟩
              exact ⟨n,.refl n,Or.inr (Or.inr (Or.inr (Or.inl
                ⟨z,src,hb,hc,hs,List.ne_nil_of_mem hmem,fun _ h => h,rfl⟩)))⟩
            · split
              · exact ⟨n,.refl n,Or.inl rfl⟩
              · obtain ⟨r,hr,hd,ht⟩ := hnode
                have hchain : r ∈ (Node z src n cls).filter (fun r => r.type.val == 5) :=
                  List.mem_filter.mpr ⟨hr,by simp [ht]⟩
                have hrn : r.name = n := by
                  obtain ⟨source,_,he⟩ := List.mem_map.mp hr
                  exact congrArg (fun r : RR => r.name) he.symm
                have hrc : r.rclass = cls := by
                  obtain ⟨source,hs,he⟩ := List.mem_map.mp hr
                  have hp := (List.mem_filter.mp hs).2
                  simp only [Bool.and_eq_true,beq_iff_eq] at hp
                  exact (congrArg (fun r : RR => r.rclass) he.symm).trans hp.2
                have hout := prepend_outcome hz (ih target (n::seen) (some (first.getD true)))
                  ((Node z src n cls).filter fun r => r.type.val == 5)
                  (by intro r hr; simpa using (List.mem_filter.mp hr).2) hchain hrc ht hd
                simpa only [hrn,Node] using hout

theorem negativeSoa_singleton {z : Zone} (hz : z.Valid) : ∃ soa, negativeSoa z = [soa] := by
  obtain ⟨soa,hs,_,mn,rn,serial,refresh,retry,expire,minimum,hd,_⟩ := hz.2.2.2.2.1
  simp only [negativeSoa,hs,List.map_cons,List.map_nil]
  exact ⟨_,rfl⟩

theorem distinct_keeps_unique_class {rs : List RR} {r : RR} (hr : r ∈ rs)
    (hw : RDataOnLoad r) (hu : ∀ x ∈ rs, x.rclass = r.rclass → x = r) : r ∈ distinct rs := by
  obtain ⟨representative,hm,hs⟩ := distinct_covers_sameRR hr hw
  have he := hu representative (mem_distinct hm) hs.1.2.1
  exact he ▸ hm

theorem any_negative_contract {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (qn : Dns.Question) (cls : Fin (2^16))
    (hcls : cls ∈ (zs.map (·.rclass)).eraseDups) {z : Zone} (hzmem : z ∈ zs)
    (ha : (answerIn zs qn.qtype.val cls fuel qn.qname [] none).authority = negativeSoa z)
    (cfg : Config) (q : Message) :
    Dns.NegativeSoaTtl (protocolZone z) z.records q
      (responseMessage cfg q (authorityPlan zs fuel {qn with qclass:=255})) := by
  let plans := ((zs.map (·.rclass)).eraseDups).map fun cls =>
    answerIn zs qn.qtype.val cls fuel qn.qname [] none
  let flat := plans.flatMap (·.authority)
  have hmember {r : RR} (hr : r ∈ negativeSoa z) : r ∈ flat := by
    exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨cls,hcls,rfl⟩,ha ▸ hr⟩
  have hunique {r : RR} (hr : r ∈ negativeSoa z) :
      ∀ x ∈ flat, x.rclass = r.rclass → x = r := by
    intro x hx hclass
    have hrclass := AnswerData.answerIn_authority_class hz qn.qtype.val cls fuel qn.qname [] none r (ha ▸ hr)
    obtain ⟨plan,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨other,_,rfl⟩ := List.mem_map.mp hp
    have hxclass := AnswerData.answerIn_authority_class hz qn.qtype.val other fuel qn.qname [] none x hx
    have he : other = cls := hxclass.symm.trans (hclass.trans hrclass)
    rw [he,ha] at hx
    obtain ⟨soa,hsoa⟩ := negativeSoa_singleton (hz.1 z hzmem)
    rw [hsoa,List.mem_singleton] at hr hx
    exact hx.trans hr.symm
  intro source hs ht _ _ _
  obtain ⟨mn,rn,serial,refresh,retry,expire,minimum,hd,sent,hm,hsame,httl⟩ :=
    negative_ttl (hz.1 z hzmem) hs ht
  have hw := (negativeSoa_ready (hz.1 z hzmem) sent hm).2.1
  have hfirst := distinct_keeps_unique_class (hmember hm) hw (hunique hm)
  have hsecond := distinct_keeps_unique_class hfirst hw
    (fun x hx hclass => hunique hm x (mem_distinct hx) hclass)
  refine ⟨mn,rn,serial,refresh,retry,expire,minimum,hd,sent,?_,hsame,httl⟩
  change sent ∈ distinct (authorityPlan zs fuel {qn with qclass:=255}).authority
  simpa only [authorityPlan,show (255 : Fin (2^16)).val = 255 from rfl,↓reduceIte] using hsecond

theorem anyClass_outcome {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (qn : Dns.Question) (cls : Fin (2^16))
    (hcls : cls ∈ (zs.map (·.rclass)).eraseDups) :
    ∃ terminal,
      Path (answerIn zs qn.qtype.val cls fuel qn.qname [] none).answer cls qn.qname terminal ∧
      TerminalCaseFor zs qn.qtype.val cls terminal
        (answerIn zs qn.qtype.val cls fuel qn.qname [] none)
        (authorityPlan zs fuel {qn with qclass:=255}) := by
  obtain ⟨terminal,hpath,hcase⟩ := answerIn_outcome hz qn.qtype.val cls fuel qn.qname [] none
  refine ⟨terminal,hpath,?_⟩
  rcases hcase with hf | hext | href | hpos | hneg
  · exact Or.inl hf
  · exact Or.inr (Or.inl hext)
  · exact Or.inr (Or.inr (Or.inl href))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hpos)))
  · obtain ⟨z,hzm,hb,hc,hcause,ha,hcn,_⟩ := hneg
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨z,hzm,hb,hc,hcause,ha,hcn,any_negative_contract hz fuel qn cls hcls hzm ha⟩)))

def Resolution (zs : List Zone) (fuel : Nat) (qn : Dns.Question) (p : AnswerPlan) : Prop :=
  (qn.qclass.val = 255 → ∀ cls ∈ (zs.map (·.rclass)).eraseDups,
    ∃ terminal,
      Path (answerIn zs qn.qtype.val cls fuel qn.qname [] none).answer cls qn.qname terminal ∧
      TerminalCaseFor zs qn.qtype.val cls terminal
        (answerIn zs qn.qtype.val cls fuel qn.qname [] none) p) ∧
  (qn.qclass.val ≠ 255 → Outcome zs qn.qtype.val qn.qclass qn.qname p)

/-- Every actual selector call has a complete resolution classification.
For class ANY, the negative branch speaks about the aggregate reply that
is actually delivered, including its retained minimum-TTL SOA. -/
theorem authorityPlan_resolution {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (qn : Dns.Question) : Resolution zs fuel qn (authorityPlan zs fuel qn) := by
  constructor
  · intro h255 cls hcls
    have hc : qn.qclass = 255 := Fin.ext h255
    have heqn : {qn with qclass:=255} = qn := by cases qn; simp_all
    simpa only [heqn] using anyClass_outcome hz fuel qn cls hcls
  · intro hnormal
    simpa only [authorityPlan,hnormal,↓reduceIte] using
      answerIn_outcome hz qn.qtype.val qn.qclass fuel qn.qname [] none

def anyQuery (n : Name) : Message :=
  ⟨⟨1,false,0,false,false,false,false,0,0⟩,[⟨n,1,255⟩],[],[],[]⟩

/-- Turning exhausted class searches into an empty successful response
cannot report NODATA without the authoritative negative SOA. -/
theorem empty_any_success_rejected {z : Zone} (hz : z.Valid) (n : Name)
    (hn : (protocolZone z).Contains n) (cfg : Config) :
    ¬ Dns.NegativeSoaTtl (protocolZone z) z.records (anyQuery n)
      (responseMessage cfg (anyQuery n) ⟨false,0,[],[]⟩) := by
  intro h
  obtain ⟨soa,hsoa,hname,_⟩ := hz.2.2.2.2.1
  have hs : soa ∈ z.records := by
    have hm : soa ∈ z.records.filter (fun r => r.type.val == 6) := by rw [hsoa]; simp
    exact (List.mem_filter.mp hm).1
  have ht : soa.type.val = 6 := by
    have hm : soa ∈ z.records.filter (fun r => r.type.val == 6) := by rw [hsoa]; simp
    simpa using (List.mem_filter.mp hm).2
  have hnot : ¬ Dns.TerminalAnswer (anyQuery n)
      (responseMessage cfg (anyQuery n) ⟨false,0,[],[]⟩) soa.rclass := by
    intro hterminal
    obtain ⟨r,hr,_⟩ := hterminal ⟨n,1,255⟩ (by simp [anyQuery]) (Or.inr rfl)
    simp [responseMessage,distinct] at hr
  obtain ⟨_,_,_,_,_,_,_,_,sent,hmem,_⟩ := h soa hs ht ((sameName_iff _ _).mp hname)
    (Or.inr ⟨response_rcode (by decide) cfg (anyQuery n),hnot⟩)
    ⟨⟨n,1,255⟩,by simp [anyQuery],Or.inr rfl,n,.question n rfl,hn,
      by simp [responseMessage,distinct]⟩
  simp [responseMessage,distinct] at hmem

#print axioms empty_any_success_rejected
#print axioms authorityPlan_resolution
#print axioms answerIn_outcome
#print axioms anyClass_outcome

end DnsEngine.NegativeSelection
