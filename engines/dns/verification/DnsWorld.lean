import DnsProvisioning
import DnsDecodedNames

namespace DnsEngine.World

open Dns (Name RR RData)
open DnsEngine.Semantics DnsEngine.Authority
open DnsEngine.Provisioning

/-- A concrete external authority's address datum. A is specific to class
IN; the other classes retain their opaque TYPE A representation. -/
def externalAddress (n : Name) (cls : Fin (2^16)) : RR :=
  ⟨n, 1, cls, 0, if cls.val = 1 then .a 3221225985 else .unknown [192, 0, 2, 1]⟩

def targetAddress (zs : List Zone) (n : Name) (cls : Fin (2^16)) : RR :=
  match nodeAt zs n cls with
  | none => externalAddress n cls
  | some node => (node.find? isAddress).getD (externalAddress n cls)

def completedAddresses (zs : List Zone) : List RR :=
  (sourceRecords zs).flatMap fun r => (targetRequirements r).filterMap fun target =>
    if target.2 then some (targetAddress zs target.1 r.rclass) else none

/-- The server's real source data together with explicit data supplied by
target authorities. Locally owned targets use actual local answers. -/
def worldData (zs : List Zone) : List RR := sourceRecords zs ++ completedAddresses zs

theorem nodeAt_fields {zs : List Zone} {n : Name} {cls : Fin (2^16)} {node : List RR}
    (h : nodeAt zs n cls = some node) : ∀ r ∈ node, r.name = n ∧ r.rclass = cls := by
  unfold nodeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
        intro r hr
        cases hr
      · cases h
        intro r hr
        obtain ⟨source, hm, rfl⟩ := List.mem_map.mp hr
        have hc := (List.mem_filter.mp hm).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨rfl, hc.2⟩
    · cases h

theorem targetAddress_fields {zs : List Zone} {n : Name} {cls : Fin (2^16)}
    (hok : localTargetOK zs n cls true = true) :
    isAddress (targetAddress zs n cls) = true ∧
    (targetAddress zs n cls).name = n ∧ (targetAddress zs n cls).rclass = cls := by
  cases hn : nodeAt zs n cls with
  | none => simp [targetAddress, hn, externalAddress, isAddress]
  | some node =>
    have haddr : node.any isAddress = true := by
      have hp : (cnameTarget node).isNone = true ∧ node.any isAddress = true := by
        simpa [localTargetOK, hn] using hok
      exact hp.2
    cases hf : node.find? isAddress with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      obtain ⟨r, hr, ha⟩ := List.any_eq_true.mp haddr
      exact (hnone r hr ha).elim
    | some r =>
      have hm := List.mem_of_find?_eq_some hf
      have ha := List.find?_some hf
      simpa [targetAddress, hn, hf] using And.intro ha (nodeAt_fields hn r hm)

theorem local_source_target_ok {zs : List Zone} (h : localTargetsOK zs = true)
    {r : RR} (hr : r ∈ sourceRecords zs) {target : Name × Bool}
    (ht : target ∈ targetRequirements r) :
    localTargetOK zs target.1 r.rclass target.2 = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h r hr) target ht

theorem completed_address_origin {zs : List Zone} {r : RR} (hr : r ∈ completedAddresses zs) :
    ∃ source ∈ sourceRecords zs, ∃ n, (n, true) ∈ targetRequirements source ∧
      r = targetAddress zs n source.rclass := by
  obtain ⟨source, hs, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨target, ht, hv⟩ := List.mem_filterMap.mp hr
  split at hv
  · rename_i hn
    have he : r = targetAddress zs target.1 source.rclass := Option.some.inj hv |>.symm
    exact ⟨source, hs, target.1, hn ▸ ht, he⟩
  · cases hv

theorem completed_addresses_are_addresses {zs : List Zone} (h : localTargetsOK zs = true)
    {r : RR} (hr : r ∈ completedAddresses zs) : isAddress r = true := by
  obtain ⟨source, hs, n, ht, rfl⟩ := completed_address_origin hr
  exact (targetAddress_fields (local_source_target_ok h hs ht)).1

theorem target_address_in_world {zs : List Zone} {r : RR} (hr : r ∈ sourceRecords zs)
    {n : Name} (ht : (n, true) ∈ targetRequirements r) : targetAddress zs n r.rclass ∈ worldData zs := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨r, hr, List.mem_filterMap.mpr ?_⟩
  exact ⟨(n, true), ht, rfl⟩

theorem externalAddress_onload (n : Name) (cls : Fin (2^16)) : RDataOnLoad (externalAddress n cls) := by
  by_cases hc : cls.val = 1
  · have hconstant : RDataOnLoad (⟨[], 1, 1, 0, .a 3221225985⟩ : RR) := by decide +kernel
    have heq : cls = (1 : Fin (2^16)) := Fin.ext hc
    subst cls
    exact hconstant
  · simp [RDataOnLoad, externalAddress, hc, flatRData, Dns.rdataFormat, Dns.RRType.a, Dns.RRClass.inet,
      Dns.decodeRData, Dns.slice, pure, Except.pure]

theorem nodeAt_onload {zs : List Zone} (hz : ZonesValid zs) {n : Name} {cls : Fin (2^16)}
    {node : List RR} (h : nodeAt zs n cls = some node) : ∀ r ∈ node, RDataOnLoad r := by
  unfold nodeAt at h
  split at h
  · cases h
  · rename_i z hb
    have hzv := hz.1 z (bestZone_mem hb)
    split at h
    · split at h
      · cases h
        intro r hr
        cases hr
      · cases h
        intro r hr
        obtain ⟨source, hm, rfl⟩ := List.mem_map.mp hr
        have hc := (List.mem_filter.mp (List.mem_filter.mp hm).1).1
        exact (hzv.2.2.2.2.2.1 source hc).2.2.2.2.2.2.2
    · cases h

theorem targetAddress_onload {zs : List Zone} (hz : ZonesValid zs) (n : Name) (cls : Fin (2^16)) :
    RDataOnLoad (targetAddress zs n cls) := by
  cases hn : nodeAt zs n cls with
  | none => simpa [targetAddress, hn] using externalAddress_onload n cls
  | some node =>
    cases hf : node.find? isAddress with
    | none => simpa [targetAddress, hn, hf] using externalAddress_onload n cls
    | some r =>
      have hr := nodeAt_onload hz hn r (List.mem_of_find?_eq_some hf)
      simpa [targetAddress, hn, hf] using hr

theorem bestZone_equiv {zs : List Zone} {a b : Name} (he : Dns.Name.Equiv a b)
    (cls : Fin (2^16)) : bestZone zs a cls = bestZone zs b cls := by
  have hf : (fun z : Zone => z.rclass == cls && below a z.origin) =
      (fun z : Zone => z.rclass == cls && below b z.origin) := by
    funext z
    rw [below_equiv_left he]
  unfold bestZone
  rw [hf]

theorem sourceRecords_origin {zs : List Zone} {r : RR} (hr : r ∈ sourceRecords zs) :
    ∃ z ∈ zs, r ∈ z.eligible ∧ bestZone zs r.name r.rclass = some z := by
  obtain ⟨z, hz, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨hr, hb⟩ := List.mem_filter.mp hr
  exact ⟨z, hz, hr, by simpa only [decide_eq_true_eq] using hb⟩

theorem sourceRecords_onload {zs : List Zone} (hz : ZonesValid zs) {r : RR}
    (hr : r ∈ sourceRecords zs) : RDataOnLoad r := by
  obtain ⟨z, hzm, hr, _⟩ := sourceRecords_origin hr
  have hm := (List.mem_filter.mp hr).1
  exact ((hz.1 z hzm).2.2.2.2.2.1 r hm).2.2.2.2.2.2.2

theorem sourceCname_contains {z : Zone} (hz : z.Valid) {r : RR} (hr : r ∈ z.eligible)
    (ht : r.type.val = 5) : (protocolZone z).Contains r.name := by
  have hm := (List.mem_filter.mp hr).1
  refine ⟨(below_iff _ _).mp (hz.2.2.2.2.2.1 r hm).2.1, ?_⟩
  rcases ((eligible_data z).2 r hm).mp hr with hclear | husable
  · exact hclear
  · simp [Dns.CutDataUsable, ht, Dns.RRType.ns, Dns.RRType.a, Dns.RRType.aaaa] at husable

theorem source_alias_node {zs : List Zone} (hz : ZonesValid zs) {c : RR}
    (hr : c ∈ sourceRecords zs) (ht : c.type.val = 5) {n target : Name} {cls : Fin (2^16)}
    (hname : Dns.Name.Equiv c.name n) (hclass : c.rclass = cls) (hdata : c.rdata = .cname target) :
    ∃ node, nodeAt zs n cls = some node ∧ cnameTarget node ≠ none := by
  obtain ⟨z, hzm, hce, hb⟩ := sourceRecords_origin hr
  have hcfg := (List.mem_filter.mp hce).1
  have hzv := hz.1 z hzm
  have hcr := sourceCname_contains hzv hce ht
  have hn : (protocolZone z).Contains n := by
    constructor
    · unfold Dns.Name.AtOrBelow
      rw [← hname]
      exact hcr.1
    · intro cut hc hbelow
      apply hcr.2 cut hc
      unfold Dns.Name.AtOrBelow at hbelow ⊢
      rwa [hname]
  have hbn : bestZone zs n cls = some z := by
    rw [← hclass, ← bestZone_equiv hname]
    exact hb
  have hauth : z.authoritative n = true := by
    have hbelow : below n z.origin = true := (below_iff _ _).mpr hn.1
    simp [Zone.authoritative, hbelow, (cutFor_none_iff _ _).mpr hn.2]
  have hsrc := source_of_record hn hcfg hname
  let node := (atName z.eligible n cls).map fun r => { r with name := n }
  refine ⟨node, by simp [nodeAt, hbn, hauth, hsrc, node], ?_⟩
  apply cname_target_not_none (r := { c with name := n }) (target := target) _ ht hdata
  apply List.mem_map.mpr
  refine ⟨c, List.mem_filter.mpr ⟨hce, ?_⟩, rfl⟩
  simp [(sameName_iff _ _).mpr hname, hclass]

theorem address_format {r : RR} (ha : isAddress r = true) :
    Dns.rdataFormat r.type.val r.rclass.val = .a ∨
    Dns.rdataFormat r.type.val r.rclass.val = .aaaa ∨
    Dns.rdataFormat r.type.val r.rclass.val = .unknown := by
  have ht : r.type.val = 1 ∨ r.type.val = 28 := by simpa [isAddress] using ha
  rcases ht with ht | ht
  · rw [ht]
    change ((if r.rclass.val = 1 then Dns.RDataFormat.a else .unknown) = .a ∨
      (if r.rclass.val = 1 then Dns.RDataFormat.a else .unknown) = .aaaa ∨
      (if r.rclass.val = 1 then Dns.RDataFormat.a else .unknown) = .unknown)
    split <;> simp
  · rw [ht]
    change ((if r.rclass.val = 1 then Dns.RDataFormat.aaaa else .unknown) = .a ∨
      (if r.rclass.val = 1 then Dns.RDataFormat.aaaa else .unknown) = .aaaa ∨
      (if r.rclass.val = 1 then Dns.RDataFormat.aaaa else .unknown) = .unknown)
    split <;> simp

theorem decodeRData_address_shape {b : Dns.Bytes} {opq : Bool} {tbl : Dns.Table}
    {fmt : Dns.RDataFormat} {s e : Nat} {rd : RData} {tbl' : Dns.Table}
    (hf : fmt = .a ∨ fmt = .aaaa ∨ fmt = .unknown)
    (h : Dns.decodeRData b opq tbl fmt s e = .ok (rd, tbl')) :
    (∃ addr, rd = .a addr) ∨ (∃ addr, rd = .aaaa addr) ∨ (∃ data, rd = .unknown data) := by
  rcases hf with rfl | rfl | rfl
  all_goals simp only [Dns.decodeRData, bind, Except.bind, pure, Except.pure] at h
  all_goals repeat' first | split at h | cases h
  all_goals first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem address_no_targets {r : RR} (hw : RDataOnLoad r) (ha : isAddress r = true) :
    targetRequirements r = [] := by
  have hf := address_format ha
  have hd := hw.2
  cases he : Dns.decodeRData (flatRData r.rdata) false [] (Dns.rdataFormat r.type.val r.rclass.val)
      0 (flatRData r.rdata).length with
  | error _ => simp [he] at hd
  | ok p =>
    obtain ⟨rd, tbl⟩ := p
    have hrd : rd = r.rdata := by simpa [he] using hd
    rcases decodeRData_address_shape hf he with ⟨addr, had⟩ | ⟨addr, had⟩ | ⟨data, had⟩
    all_goals simp [targetRequirements, ← hrd, had]

theorem world_target_not_alias {zs : List Zone} (hz : ZonesValid zs) (h : localTargetsOK zs = true)
    {n : Name} {cls : Fin (2^16)} (hok : localTargetOK zs n cls false = true) :
    ¬ Dns.isAlias (worldData zs) n cls := by
  rintro ⟨c, hc, ht, hn, hclass⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨target, hdata⟩ := cname_source_target (sourceRecords_onload hz hc) ht
    obtain ⟨node, hnode, hcn⟩ := source_alias_node hz hc ht hn hclass hdata
    have hnone : cnameTarget node = none := by
      simpa [localTargetOK, hnode] using hok
    exact hcn hnone
  · have ha := completed_addresses_are_addresses h hc
    simp [isAddress, ht, Dns.RRType.cname] at ha

theorem checked_target_not_alias {zs : List Zone} (hz : ZonesValid zs) (h : localTargetsOK zs = true)
    {a : RR} (ha : a ∈ sourceRecords zs) {n : Name} {needs : Bool}
    (hm : (n, needs) ∈ targetRequirements a) : ¬ Dns.isAlias (worldData zs) n a.rclass := by
  apply world_target_not_alias hz h
  have hok := local_source_target_ok h ha hm
  cases hn : nodeAt zs n a.rclass with
  | none => simp [localTargetOK, hn]
  | some node =>
    have hc : (cnameTarget node).isNone = true := by
      have hp : (cnameTarget node).isNone = true ∧
          (!needs || node.any isAddress) = true := by simpa [localTargetOK, hn] using hok
      exact hp.1
    simpa [localTargetOK, hn] using hc

theorem world_targets_not_aliases {zs : List Zone} (hz : ZonesValid zs) (h : localTargetsOK zs = true) :
    Dns.TargetsNotAliases (worldData zs) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have handle (n : Name) (needs : Bool) (hm : (n, needs) ∈ targetRequirements a) :
        ¬ Dns.isAlias (worldData zs) n a.rclass := checked_target_not_alias hz h ha hm
    refine ⟨?_, ?_, ?_⟩
    · intro n hd
      exact handle n true (by simp [targetRequirements, hd])
    · intro n hd
      exact handle n false (by simp [targetRequirements, hd])
    · intro preference n hd
      exact handle n true (by simp [targetRequirements, hd])
  · obtain ⟨source, hs, n, ht, rfl⟩ := completed_address_origin ha
    have hn := address_no_targets (targetAddress_onload hz n source.rclass)
      (targetAddress_fields (local_source_target_ok h hs ht)).1
    refine ⟨?_, ?_, ?_⟩
    all_goals intro name hd
    · simp [targetRequirements, hd] at hn
    · simp [targetRequirements, hd] at hn
    · intro hd'
      simp [targetRequirements, hd'] at hn

theorem checked_target_address {zs : List Zone} (h : localTargetsOK zs = true)
    {a : RR} (ha : a ∈ sourceRecords zs) {n : Name} (ht : (n, true) ∈ targetRequirements a) :
    Dns.hasAddress (worldData zs) n a.rclass := by
  obtain ⟨haddr, hname, hclass⟩ := targetAddress_fields (local_source_target_ok h ha ht)
  refine ⟨targetAddress zs n a.rclass, target_address_in_world ha ht, ?_, ?_, hclass⟩
  · simpa [isAddress, Dns.RRType.a, Dns.RRType.aaaa] using haddr
  · rw [hname]
    rfl

theorem world_targets_have_addresses {zs : List Zone} (hz : ZonesValid zs)
    (h : localTargetsOK zs = true) : Dns.NsMxTargetsHaveAddresses (worldData zs) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have address (n : Name) (ht : (n, true) ∈ targetRequirements a) :
        Dns.hasAddress (worldData zs) n a.rclass := checked_target_address h ha ht
    exact ⟨fun n hd => address n (by simp [targetRequirements, hd]),
      fun p n hd => address n (by simp [targetRequirements, hd])⟩
  · obtain ⟨source, hs, n, ht, rfl⟩ := completed_address_origin ha
    have hn := address_no_targets (targetAddress_onload hz n source.rclass)
      (targetAddress_fields (local_source_target_ok h hs ht)).1
    refine ⟨?_, ?_⟩
    · intro name hd
      simp [targetRequirements, hd] at hn
    · intro preference name hd
      simp [targetRequirements, hd] at hn

theorem world_srv_targets {zs : List Zone} (hz : ZonesValid zs) (h : localTargetsOK zs = true) :
    Dns.SrvTargetsValid (worldData zs) := by
  intro r hr ht fixed n hd hn
  rcases List.mem_append.mp hr with hr | hr
  · have hm : (n, true) ∈ targetRequirements r := by simp [targetRequirements, hd, ht, hn]
    exact ⟨checked_target_not_alias hz h hr hm, checked_target_address h hr hm⟩
  · have ha := completed_addresses_are_addresses h hr
    simp [isAddress, ht] at ha

theorem world_provisioning {zs : List Zone} (hz : ZonesValid zs) (h : localTargetsOK zs = true) :
    Dns.TargetsNotAliases (worldData zs) ∧
    Dns.NsMxTargetsHaveAddresses (worldData zs) ∧ Dns.SrvTargetsValid (worldData zs) :=
  ⟨world_targets_not_aliases hz h, world_targets_have_addresses hz h, world_srv_targets hz h⟩

theorem admitted_world_provisioning {zs : List Zone} (hz : ZonesValid zs) :
    Dns.TargetsNotAliases (worldData zs) ∧
    Dns.NsMxTargetsHaveAddresses (worldData zs) ∧ Dns.SrvTargetsValid (worldData zs) :=
  world_provisioning hz hz.2.2

theorem completed_addresses_onload {zs : List Zone} (hz : ZonesValid zs) :
    ∀ r ∈ completedAddresses zs, RDataOnLoad r := by
  intro r hr
  obtain ⟨source, _, n, _, rfl⟩ := completed_address_origin hr
  exact targetAddress_onload hz _ _

theorem target_requirement_name_valid {r : RR} (hw : RDataOnLoad r) {n : Name} {needs : Bool}
    (ht : (n, needs) ∈ targetRequirements r) : n.Valid := by
  have hv := Interface.rdataOnLoad_names_valid hw
  cases hd : r.rdata <;> simp_all [targetRequirements, Interface.RDataNamesValid]
  split at ht <;> simp_all

theorem completed_address_names_valid {zs : List Zone} (hz : ZonesValid zs) :
    ∀ r ∈ completedAddresses zs, r.name.Valid := by
  intro r hr
  obtain ⟨source, hs, n, ht, rfl⟩ := completed_address_origin hr
  have hn := target_requirement_name_valid (sourceRecords_onload hz hs) ht
  rw [(targetAddress_fields (local_source_target_ok hz.2.2 hs ht)).2.1]
  exact hn

theorem world_records_wellformed {zs : List Zone} (hz : ZonesValid zs) :
    ∀ r ∈ worldData zs, r.name.Valid ∧ RDataOnLoad r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨z, hzm, he, _⟩ := sourceRecords_origin hr
    have hm := (List.mem_filter.mp he).1
    exact ⟨((hz.1 z hzm).2.2.2.2.2.1 r hm).1, sourceRecords_onload hz hr⟩
  · exact ⟨completed_address_names_valid hz r hr, completed_addresses_onload hz r hr⟩

namespace Examples

open DnsEngine.Semantics.Examples (apex primary soa ns address)

def missingAddressZone : Zone := ⟨apex, 1, primary, [soa, ns]⟩

theorem missing_zone_wellformed : missingAddressZone.Valid := by
  letI (n : Name) : Decidable (Dns.Name.Valid n) := by
    unfold Dns.Name.Valid Dns.Label.Valid; infer_instance
  refine ⟨by decide, by decide, by decide, ⟨ns, by decide, by decide, by decide⟩,
    ⟨soa, by decide, by decide, primary, primary, 1, 60, 30, 600, 30, rfl, by decide⟩,
    ?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro r hr
    simp only [missingAddressZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      exact ⟨by decide, by decide, rfl, by decide, by decide, by decide,
        (fun h _ => absurd h (by decide)), by decide +kernel⟩
  · intro r hr ht
    simp only [missingAddressZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact absurd ht (by decide)
  · intro r hr ht
    simp only [missingAddressZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact absurd ht (by decide)

/-- The former alias-only checks accepted this local NS target without
an address. The computed local target check rejects the configuration. -/
theorem missing_address_rejected :
    missingAddressZone.Valid ∧
    cnameTarget (atName missingAddressZone.records primary 1) = none ∧
    localTargetsOK [missingAddressZone] = false ∧ ¬ ZonesValid [missingAddressZone] := by
  refine ⟨missing_zone_wellformed, by decide, by decide +kernel, ?_⟩
  intro hz
  exact absurd hz.2.2 (by decide +kernel)

def externalTarget : Name := [[110], [111]]
def externalNs : RR := ⟨apex, 2, 1, 60, .ns externalTarget⟩
def externalZone : Zone := ⟨apex, 1, primary, [soa, externalNs]⟩

theorem external_zone_valid : ZonesValid [externalZone] := by
  letI (n : Name) : Decidable (Dns.Name.Valid n) := by
    unfold Dns.Name.Valid Dns.Label.Valid; infer_instance
  refine ⟨?_, List.pairwise_singleton _ _, by decide +kernel⟩
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  refine ⟨by decide, by decide, by decide, ⟨externalNs, by decide, by decide, by decide⟩,
    ⟨soa, by decide, by decide, primary, primary, 1, 60, 30, 600, 30, rfl, by decide⟩,
    ?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro r hr
    simp only [externalZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      exact ⟨by decide, by decide, rfl, by decide, by decide, by decide,
        (fun h _ => absurd h (by decide)), by decide +kernel⟩
  · intro r hr ht
    simp only [externalZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact absurd ht (by decide)
  · intro r hr ht
    simp only [externalZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact absurd ht (by decide)

/-- The NS target lies outside loaded authority. Its real nonempty world
address exists without requiring the engine to retain it as local data. -/
theorem external_world_positive :
    nodeAt [externalZone] externalTarget 1 = none ∧
    (externalAddress externalTarget 1) ∈ worldData [externalZone] ∧
    (externalAddress externalTarget 1).rdata = .a 3221225985 ∧
    RDataOnLoad (externalAddress externalTarget 1) ∧
    Dns.NsMxTargetsHaveAddresses (worldData [externalZone]) :=
  ⟨by decide, by decide +kernel, by decide, externalAddress_onload _ _,
    (admitted_world_provisioning external_zone_valid).2.1⟩

def child : Name := [[99], [101]]
def childServer : Name := [[110], [99], [101]]
def childNs : RR := ⟨child, 2, 1, 60, .ns childServer⟩
def ignoredCname : RR := ⟨childServer, 5, 1, 60, .cname primary⟩
def ignoredZone : Zone := ⟨apex, 1, primary, [soa, ns, address, childNs, ignoredCname]⟩

theorem ignored_zone_valid : ZonesValid [ignoredZone] := by
  letI (n : Name) : Decidable (Dns.Name.Valid n) := by
    unfold Dns.Name.Valid Dns.Label.Valid; infer_instance
  refine ⟨?_, List.pairwise_singleton _ _, by decide +kernel⟩
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  refine ⟨by decide, by decide, by decide, ⟨ns, by decide, by decide, by decide⟩,
    ⟨soa, by decide, by decide, primary, primary, 1, 60, 30, 600, 30, rfl, by decide⟩,
    ?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro r hr
    simp only [ignoredZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, rfl, by decide, by decide, by decide,
        (fun h _ => absurd h (by decide)), by decide +kernel⟩
  · intro r hr ht s hs
    simp only [ignoredZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> try exact absurd ht (by decide)
    have hat : atName ignoredZone.records ignoredCname.name ignoredZone.rclass = [ignoredCname] := by decide
    rw [hat, List.mem_singleton] at hs
    exact Or.inl hs
  · intro r hr ht
    simp only [ignoredZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact absurd ht (by decide)

/-- A raw alias lookup wrongly rejected this parent zone. The actual
delegation excludes that stray CNAME and uses the child authority's facts. -/
theorem ignored_alias_not_used :
    cnameTarget (atName ignoredZone.records childServer 1) = some primary ∧
    ignoredCname ∉ ignoredZone.eligible ∧ localTargetsOK [ignoredZone] = true ∧
    Dns.TargetsNotAliases (worldData [ignoredZone]) :=
  ⟨by decide, by decide, by decide +kernel, (admitted_world_provisioning ignored_zone_valid).1⟩

theorem ignored_rejection_forbidden (cfg : Config) :
    ¬ Transition cfg {} (.replaceZones [ignoredZone]) none {} := by
  intro h
  cases h with
  | rejectZones _ hbad => exact hbad ignored_zone_valid

end Examples

#print axioms world_provisioning
#print axioms admitted_world_provisioning
#print axioms completed_addresses_onload
#print axioms completed_address_names_valid
#print axioms world_records_wellformed
#print axioms Examples.missing_zone_wellformed
#print axioms Examples.missing_address_rejected
#print axioms Examples.external_zone_valid
#print axioms Examples.external_world_positive
#print axioms Examples.ignored_zone_valid
#print axioms Examples.ignored_alias_not_used
#print axioms Examples.ignored_rejection_forbidden

end DnsEngine.World
