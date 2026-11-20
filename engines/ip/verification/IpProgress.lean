import IpReassembly4
import IpReassembly6
import IpIcmpResponder

/-! Packet admission is total. The private ICMP queues are serviced before an
external step returns; their readiness is derived from the receive rules. -/

namespace IpSpec

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes v4Ihl v4MF v4FragmentOffset)

def ControlReady (cfg : Config) (c : Control) : Prop :=
  ValidIcmp c ∧ (c.ipv6 = false → c.specDest ≠ none ∨
    (broadcastTo4 cfg c.destination || multicast4 c.destination) = true)

def ControlsReady (cfg : Config) (s : Machine) : Prop :=
  ∀ c ∈ s.controls, ControlReady cfg c

@[simp] theorem controls_report (s : Machine) (allowed : Bool) (r : Report) :
    (s.report allowed r).controls = s.controls := by
  unfold Machine.report
  split <;> rfl

theorem echoSource6_exists (cfg : Config) (valid : cfg.Valid) (c : Control) :
    ∃ source, EchoSource6 cfg c source := by
  classical
  by_cases group : (multicast6 c.destination || cfg.anycast6 c.destination) = true
  · obtain ⟨a, len, own, nonGroup, nonAny, nonZero, nonLoop⟩ := valid.source6
    refine ⟨a, ?_⟩
    simp only [EchoSource6, group, ite_true]
    exact ⟨len, own, by simpa [multicast6] using nonGroup,
      nonAny, by simpa [unspecified6] using nonZero, by simpa [loopback6] using nonLoop⟩
  · exact ⟨c.destination, by simp [EchoSource6, group]⟩

theorem icmpAction_total (cfg : Config) (valid : cfg.Valid) (s : Machine) (c : Control)
    (ready : ControlReady cfg c) : ∃ effect, IcmpAction cfg s c effect := by
  classical
  cases family : c.ipv6 with
  | false =>
    have kinds := ready.1.2.2
    simp only [family, Bool.false_eq_true, ite_false] at kinds
    rcases kinds with ⟨error, notQuench⟩ | user | echo | ⟨timestamp, _⟩ | ⟨mask, _⟩
    · simp only [icmpError4, Bool.or_eq_true, beq_iff_eq] at error
      rcases error with (((e | e) | e) | e) | e
      · exact ⟨_, .error4 family (Or.inl e)⟩
      · exact False.elim (notQuench e)
      · have message : icmp4Message c.bytes =
            .redirect (BitVec.ofNat 8 (byteAt c.bytes 1))
              (BitVec.ofNat 32 (be32 c.bytes 4)) (c.bytes.drop 8) := by simp [icmp4Message, e]
        by_cases known : (BitVec.ofNat 8 (byteAt c.bytes 1)).toNat ≤ 3
        · by_cases complete : quotedProtocol4 (c.bytes.drop 8) ≠ none
          · by_cases accepted : RedirectValid cfg s false c.source
                (destination4 (c.bytes.drop 8))
                (if (BitVec.ofNat 8 (byteAt c.bytes 1)).toNat ≥ 2 then
                  some (byteAt (c.bytes.drop 8) 1) else none)
                (natBytes 4 (BitVec.ofNat 32 (be32 c.bytes 4)).toNat)
            · exact ⟨_, .redirect4 _ _ _ family message known complete accepted⟩
            · exact ⟨_, .redirect4Bad _ _ _ family message (Or.inr (Or.inr accepted))⟩
          · exact ⟨_, .redirect4Bad _ _ _ family message (Or.inr (Or.inl (by simpa using complete)))⟩
        · exact ⟨_, .redirect4Bad _ _ _ family message (Or.inl (by omega))⟩
      · exact ⟨_, .error4 family (Or.inr (Or.inl e))⟩
      · exact ⟨_, .error4 family (Or.inr (Or.inr e))⟩
    · exact ⟨_, .user4 family (Or.inl user)⟩
    · have message : icmp4Message c.bytes =
          .echo (BitVec.ofNat 8 (byteAt c.bytes 1)) (BitVec.ofNat 16 (be16 c.bytes 4))
            (BitVec.ofNat 16 (be16 c.bytes 6)) (c.bytes.drop 8) := by simp [icmp4Message, echo]
      cases replyable : singleHost4 cfg c.source with
      | false => exact ⟨_, .echo4NoDestination _ _ _ _ family message replyable⟩
      | true =>
        rcases ready.2 family with has | group
        · cases specific : c.specDest with
          | none => exact False.elim (has specific)
          | some a => exact ⟨_, .echo4 _ _ _ _ a family message specific replyable⟩
        · exact ⟨_, .echo4Group _ _ _ _ family message group⟩
    · rcases timestamp with request | reply
      · exact ⟨_, .timestampDisabled family request⟩
      · exact ⟨_, .user4 family (Or.inr reply)⟩
    · exact ⟨_, .service4 family mask⟩
  | true =>
    have kinds := ready.1.2.2
    simp only [family, ite_true] at kinds
    rcases kinds with error | echo | reply | a | b | c' | d
    · exact ⟨_, .error6 family error⟩
    · have message : icmp6Message c.bytes =
          .echoRequest (BitVec.ofNat 8 (byteAt c.bytes 1)) (BitVec.ofNat 16 (be16 c.bytes 4))
            (BitVec.ofNat 16 (be16 c.bytes 6)) (c.bytes.drop 8) := by simp [icmp6Message, echo]
      by_cases replyable : unspecified6 c.source = false ∧ loopback6 c.source = false
      · obtain ⟨source, chosen⟩ := echoSource6_exists cfg valid c
        exact ⟨_, .echo6 _ _ _ _ source family message chosen replyable⟩
      · have bad : unspecified6 c.source = true ∨ loopback6 c.source = true := by
          cases a : unspecified6 c.source <;> cases b : loopback6 c.source <;> simp_all
        exact ⟨_, .echo6NoDestination _ _ _ _ family message bad⟩
    · exact ⟨_, .user6 family reply⟩
    · exact ⟨_, .service6 family (Or.inl a)⟩
    · exact ⟨_, .service6 family (Or.inr (Or.inl b))⟩
    · exact ⟨_, .service6 family (Or.inr (Or.inr (Or.inl c')))⟩
    · exact ⟨_, .service6 family (Or.inr (Or.inr (Or.inr d)))⟩

theorem errorAction_total (cfg : Config) (s : Machine) (r : Report) :
    ∃ effect, ErrorAction cfg s r effect := by
  classical
  by_cases source : ∃ a, ErrorSource cfg r a
  · obtain ⟨a, chosen⟩ := source
    by_cases enabled : r.ipv6 = true ∧ r.kind = 1 → cfg.unreachable6 = true
    · by_cases credit : r.ipv6 = true → 1000 ≤ s.errorCredit
      · cases family : r.ipv6 with
        | true => exact ⟨_, .send a (r.invoking.take 1232) chosen enabled credit (by simp [family])
            (by simp [family])⟩
        | false =>
          have ihl : v4Ihl r.invoking < 16 := by
            change byteAt r.invoking 0 % 16 < 16
            omega
          refine ⟨_, .send a (r.invoking.take (v4Ihl r.invoking * 4 + 8)) chosen enabled credit ?_ ?_⟩
          · simp only [family, Bool.false_eq_true, ite_false, List.length_take]
            exact ⟨List.take_prefix _ _, by omega⟩
          · simp only [family, Bool.false_eq_true, ite_false, List.length_take]
            omega
      · have family : r.ipv6 = true := by cases h : r.ipv6 <;> simp_all
        exact ⟨_, .limited family (by
          have missing : ¬ 1000 ≤ s.errorCredit := fun enough => credit (fun _ => enough)
          omega)⟩
    · have family : r.ipv6 = true := by cases h : r.ipv6 <;> simp_all
      have kind : r.kind = 1 := by by_contra h; exact enabled (fun pair => False.elim (h pair.2))
      have disabled : cfg.unreachable6 = false := by cases h : cfg.unreachable6 <;> simp_all
      exact ⟨_, .disabled family kind disabled⟩
  · exact ⟨_, .noSource (by simpa using source)⟩

theorem icmpDrain_total (cfg : Config) (valid : cfg.Valid) (s : Machine)
    (ready : ControlsReady cfg s) : ∃ after, IcmpDrain cfg s after := by
  classical
  induction total : s.controls.length + s.errors.length using Nat.strong_induction_on generalizing s with
  | h count ih =>
    cases controls : s.controls with
    | cons c rest =>
      obtain ⟨effect, action⟩ := icmpAction_total cfg valid s c (ready c (by simp [controls]))
      have decrease : (effect.apply {s with controls := rest}).controls.length +
          (effect.apply {s with controls := rest}).errors.length < count := by
        simp only [IcmpEffect.apply]
        simp only [controls, List.length_cons] at total
        omega
      obtain ⟨after, drain⟩ := ih _ decrease (effect.apply {s with controls := rest})
        (fun c member => ready c (by simp only [IcmpEffect.apply] at member; simp [controls, member])) rfl
      exact ⟨after, .control s after c rest effect controls action drain⟩
    | nil =>
      cases errors : s.errors with
      | nil => exact ⟨s, .done s controls errors⟩
      | cons r rest =>
        obtain ⟨effect, action⟩ := errorAction_total cfg s r
        have decrease : (effect.apply {s with errors := rest}).controls.length +
            (effect.apply {s with errors := rest}).errors.length < count := by
          simp only [IcmpEffect.apply, controls, List.length_nil]
          simp only [controls, errors, List.length_nil, List.length_cons, Nat.zero_add] at total
          omega
        obtain ⟨after, drain⟩ := ih _ decrease (effect.apply {s with errors := rest})
          (by intro c member; simp [IcmpEffect.apply, controls] at member) rfl
        exact ⟨after, .error s after r rest effect errors action drain⟩

theorem stamp_destination4 (now : Nat) (spec : Option (List UInt8)) (h : List UInt8) :
    destination4 (stampHeader4 now spec h) = destination4 h := by
  by_cases long : 20 ≤ h.length
  · exact (Interface.stamp_addresses now spec h long).2
  · have small : h.length ≤ 20 := by omega
    simp [stampHeader4, List.take_of_length_le small, List.drop_eq_nil_of_le small, stampArea]

theorem dispatch4_ready {cfg : Config} {h payload : List UInt8} {fragmented reportable : Bool}
    {invoking : List UInt8} {s after : Machine}
    (step : Dispatch4 cfg h payload fragmented reportable invoking s after)
    (ready : ControlsReady cfg s) : ControlsReady cfg after := by
  classical
  cases step with
  | icmp spec protocol specific valid =>
    intro c member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | same
    · exact ready c old
    · subst same
      refine ⟨valid, fun _ => ?_⟩
      by_cases present : spec ≠ none
      · exact Or.inl present
      · right
        have missing : spec = none := by simpa using present
        have group : (broadcastTo4 cfg (destination4 h) || multicast4 (destination4 h)) = true := by
          by_contra no
          simp only [SpecDest, Bool.false_eq_true, ite_false, no] at specific
          rw [missing] at specific
          cases specific
        simpa only [control4, stamp_destination4] using group
  | _ => first | exact ready | simpa only [ControlsReady, Machine.drop, controls_report] using ready

theorem receive4_total (cfg : Config) (s : Machine) (p : List UInt8) (b : LinkCast) :
    ∃ after, Receive4 cfg s p b after := by
  classical
  by_cases ok : WellFormed4 p
  · by_cases addressed : Addressed4 cfg p b
    · cases fault : optionsFault4 p with
      | some k => exact ⟨_, .badOption s p b k ok addressed fault⟩
      | none =>
        cases route : routeOpen4 p with
        | true => exact ⟨_, .sourceRouteFailed s p b ok addressed fault route⟩
        | false =>
          have clean : Clean4 p := ⟨fault, route⟩
          by_cases whole : v4MF p = false ∧ v4FragmentOffset p = 0
          · obtain ⟨after, dispatch⟩ := Reassembly4.dispatch4_total cfg (header4 p) (payload4 p)
              false (mayReport4 cfg (datagram4 p) b) (datagram4 p) s
            exact ⟨after, .whole s s after p b ok addressed clean whole (Or.inl rfl) dispatch⟩
          · by_cases irregular : Irregular4 cfg s p
            · exact ⟨_, .irregularDrop s p b ok addressed clean whole irregular⟩
            · have fits : 20 + (piece4 p).finish ≤ limit4 cfg := by
                by_contra no
                exact irregular (Or.inr (Or.inl (by omega)))
              have ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last (piece4 p) :=
                fun r hr => by
                  by_contra bad
                  exact irregular (Or.inr (Or.inr ⟨r, hr, bad⟩))
              by_cases room : Available cfg s (key4 p)
              · by_cases done : ∃ n z, Finished
                    (accumulate s.now (s.lookup (key4 p)) (piece4 p) (zeroIf4 cfg p b (piece4 p))) n z
                · obtain ⟨n, z, finished⟩ := done
                  by_cases sized : z.header.length + n ≤ limit4 cfg
                  · by_cases ecn : ∃ code, ReassemblyEcn
                        (accumulate s.now (s.lookup (key4 p)) (piece4 p)
                          (zeroIf4 cfg p b (piece4 p))).fragments code
                    · obtain ⟨code, codeValid⟩ := ecn
                      obtain ⟨out, assembled⟩ := Reassembly4.reassembles_exists finished.2.1 finished.1
                      obtain ⟨after, dispatch⟩ := Reassembly4.dispatch4_total cfg
                        (reassembledEcn4 z.header n code) out true z.reportable z.invoking
                        (s.put (key4 p) none)
                      exact ⟨after, .finish s after p b (piece4 p) n z out code ok addressed clean whole
                        (Or.inl rfl) fits room ends finished sized assembled codeValid dispatch⟩
                    · exact ⟨_, .ecnConflict s p b (piece4 p) ok addressed clean whole (Or.inl rfl) ends
                        (by simpa using ecn)⟩
                  · exact ⟨_, .finishOversize s p b (piece4 p) n z ok addressed clean whole
                      (Or.inl rfl) fits room ends finished (by omega)⟩
                · exact ⟨_, .keep s p b (piece4 p) ok addressed clean whole (Or.inl rfl) fits room ends
                    (by simpa using done)⟩
              · have absent : s.lookup (key4 p) = none := by
                  by_contra no
                  exact room (Or.inl no)
                have full : cfg.slots ≤ s.slots.length := by
                  by_contra no
                  exact room (Or.inr (by omega))
                exact ⟨_, .full s p b ok addressed clean whole absent full⟩
    · exact ⟨_, .misaddressed s p b ok addressed⟩
  · exact ⟨_, .malformed s p b ok⟩

theorem receive4_ready {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (step : Receive4 cfg s p b after) (ready : ControlsReady cfg s) : ControlsReady cfg after := by
  cases step with
  | whole s middle p b ok addressed clean whole flush dispatch =>
      apply dispatch4_ready dispatch
      rcases flush with same | ⟨_, same⟩
      · subst same; exact ready
      · subst same; exact ready
  | finish => rename_i dispatch; exact dispatch4_ready dispatch ready
  | badOption => simpa only [ControlsReady, Machine.drop, controls_report] using ready
  | sourceRouteFailed => simpa only [ControlsReady, Machine.drop, controls_report] using ready
  | _ => exact ready

theorem dispatch6_total (cfg : Config) (valid : cfg.Valid) (s : Machine)
    (p : List UInt8) (limit protocol position : Nat) (fragmented lm : Bool) :
    ∃ after, Dispatch6 cfg p limit protocol position fragmented lm s after := by
  classical
  obtain ⟨a, _, own, _⟩ := valid.source6
  let spec := some (if multicast6 (destination6 p) then a else destination6 p)
  have specific : SpecDest cfg true (destination6 p) spec := by
    unfold SpecDest spec
    cases multicast6 (destination6 p) <;> simp [own]
  by_cases security : protocol = 50 ∨ protocol = 51
  · exact ⟨_, .ipsec s spec security specific⟩
  · by_cases icmp : protocol = 58
    · by_cases neighbor : 133 ≤ byteAt (slice p position (limit - position)) 0 ∧
          byteAt (slice p position (limit - position)) 0 ≤ 137
      · cases fragmented
        · exact ⟨_, .neighbor s spec icmp neighbor specific rfl⟩
        · exact ⟨_, .neighborBad s spec icmp neighbor specific rfl⟩
      · by_cases ok : ValidIcmp (control6 p limit position fragmented spec)
        · exact ⟨_, .icmp s spec icmp neighbor specific ok⟩
        · exact ⟨_, .icmpBad s spec icmp neighbor specific ok⟩
    · exact ⟨_, .upper s spec ⟨icmp, fun h => security (Or.inl h), fun h => security (Or.inr h)⟩ specific⟩

theorem dispatch6_ready {cfg : Config} {p : List UInt8} {limit protocol position : Nat}
    {fragmented lm : Bool} {s after : Machine}
    (step : Dispatch6 cfg p limit protocol position fragmented lm s after)
    (ready : ControlsReady cfg s) : ControlsReady cfg after := by
  cases step with
  | icmp spec protocol kind specific valid =>
    intro c member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | same
    · exact ready c old
    · subst same
      exact ⟨valid, by intro impossible; cases impossible⟩
  | _ => exact ready

theorem walk_fragment_bounds (cfg : Config) (p : List UInt8) (limit : Nat) (mc : Bool)
    {fp f : Nat} : ∀ fuel nh position field first,
    walk cfg p limit mc fuel nh position field first = .fragment fp f →
      position ≤ fp ∧ fp + 8 ≤ limit := by
  intro fuel
  induction fuel with
  | zero => intro nh position field first walked; cases walked
  | succ fuel ih =>
    intro nh position field first walked
    simp only [walk] at walked
    repeat' split at walked
    all_goals first
      | (cases walked; done)
      | (injection walked with same _; subst same; exact ⟨Nat.le_refl _, by omega⟩)
      | (obtain ⟨after, inside⟩ := ih _ _ _ _ walked; exact ⟨by omega, inside⟩)

theorem put_none_shorter {s : Machine} {k : Key} (present : s.lookup k ≠ none) :
    (s.put k none).slots.length < s.slots.length := by
  cases found : s.lookup k with
  | none => exact False.elim (present found)
  | some r =>
    obtain ⟨e, member, key, _⟩ := lookup_mem found
    simp only [Machine.put_eq, List.append_nil]
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨e, member, by simp [key]⟩

theorem fresh6_incomplete (cfg : Config) (p : List UInt8) (limit fp f now : Nat)
    (lm : Bool) (queueable : Queueable cfg p limit fp) :
    ∀ n z, ¬ Finished (accumulate now none (piece6 p limit fp)
      (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))) n z := by
  intro n z done
  obtain ⟨last, _, zero⟩ := done
  have more : fragMore p fp = false := by
    cases flag : fragMore p fp with
    | false => rfl
    | true => simp [accumulate, FinalEnd, piece6, flag] at last
  have offset : fragOffset p fp = 0 := by
    by_contra no
    have start : (piece6 p limit fp).start ≠ 0 := by simp only [piece6]; omega
    simp [accumulate, zeroIf6, start] at zero
  exact queueable.2.2.2 ⟨offset, more⟩

theorem receive6_total (cfg : Config) (valid : cfg.Valid) (s : Machine) (p : List UInt8)
    (limit nh position field : Nat) (first lm fragmented : Bool) :
    ∃ after, Receive6 cfg s p limit nh position field first lm fragmented after := by
  classical
  cases walked : walkFrom cfg p limit nh position field first with
  | upper protocol fp =>
    obtain ⟨after, dispatch⟩ := dispatch6_total cfg valid s p limit protocol fp fragmented lm
    exact ⟨after, .upper s after p limit nh position field first lm fragmented protocol fp walked dispatch⟩
  | noNext => exact ⟨s, .noNext s p limit nh position field first lm fragmented walked⟩
  | discard => exact ⟨_, .discard s p limit nh position field first lm fragmented (Or.inl walked)⟩
  | truncated => exact ⟨_, .discard s p limit nh position field first lm fragmented (Or.inr walked)⟩
  | problem code pointer exempt =>
    exact ⟨_, .problem s p limit nh position field first lm fragmented code pointer exempt walked⟩
  | fragment fp f =>
    obtain ⟨afterPosition, inside⟩ := walk_fragment_bounds cfg p limit _ _ _ _ _ _ walked
    by_cases aligned : Aligned (piece6 p limit fp)
    · by_cases short : (if fragOffset p fp = 0 then fp - 40 else 0) +
          (piece6 p limit fp).finish ≤ 65535
      · by_cases atomic : fragOffset p fp = 0 ∧ fragMore p fp = false
        · obtain ⟨after, rest⟩ := receive6_total cfg valid s p limit
            (fragNext p fp) (fp + 8) fp false lm true
          exact ⟨after, .atomic s after p limit nh position field first lm fragmented fp f walked atomic rest⟩
        · by_cases included : fragOffset p fp = 0 → headersIncluded cfg p limit fp = true
          · have queueable : Queueable cfg p limit fp := ⟨aligned, short, included, atomic⟩
            by_cases fits : Fits6 cfg p limit fp
            · by_cases room : Available cfg s (key6 p fp)
              · by_cases clean : ∀ r, s.lookup (key6 p fp) = some r → r.abandoned = false ∧
                    (∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp)) ∧
                    EndFits r.fragments r.last (piece6 p limit fp)
                · by_cases done : ∃ n z, Finished
                      (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
                        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))) n z
                  · obtain ⟨n, z, complete⟩ := done
                    by_cases sized : z.header.length - 40 + n ≤ 65535 ∧ z.header.length + n ≤ cfg.emtu6
                    · by_cases ecn : ∃ code, ReassemblyEcn
                          (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
                            (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments code
                      · obtain ⟨code0, codeValid0⟩ := ecn
                        obtain ⟨code, codeValid, codeChosen⟩ := firstEcn_available _ code0 codeValid0
                        obtain ⟨out, assembled⟩ := Reassembly4.reassembles_exists complete.2.1 complete.1
                        have present : s.lookup (key6 p fp) ≠ none := by
                          intro absent
                          rw [absent] at complete
                          exact fresh6_incomplete cfg p limit fp f s.now lm queueable n z complete
                        have decrease := put_none_shorter present
                        obtain ⟨after, rest⟩ := receive6_total cfg valid (s.put (key6 p fp) none)
                          (rebuildEcn6 z out code) (z.header.length + n) z.nextHeader z.header.length
                          z.nextHeaderField false z.linkGroup true
                        exact ⟨after, .finish s after p limit nh position field first lm fragmented fp f n z out code
                          walked queueable fits room clean complete sized assembled codeValid codeChosen rest⟩
                      · exact ⟨_, .ecnConflict s p limit nh position field first lm fragmented fp f
                          walked queueable fits (by simpa using ecn)⟩
                    · have large : 65535 < z.header.length - 40 + n ∨ cfg.emtu6 < z.header.length + n := by omega
                      exact ⟨_, .finishTooLong s p limit nh position field first lm fragmented fp f n z
                        walked queueable fits room clean complete large⟩
                  · exact ⟨_, .keep s p limit nh position field first lm fragmented fp f walked queueable fits
                      room clean (by simpa using done)⟩
                · cases found : s.lookup (key6 p fp) with
                  | none => exact False.elim (clean (by intro r impossible; rw [found] at impossible; cases impossible))
                  | some r =>
                    cases live : r.abandoned with
                    | true => exact ⟨_, .abandoned s p limit nh position field first lm fragmented fp f r
                        walked queueable fits found live⟩
                    | false =>
                      by_cases collision : ∃ old ∈ r.fragments, Overlap old (piece6 p limit fp)
                      · exact ⟨_, .overlap s p limit nh position field first lm fragmented fp f r
                          walked queueable fits found live collision⟩
                      · have disjoint : ∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp) := by simpa using collision
                        have bad : ¬ EndFits r.fragments r.last (piece6 p limit fp) := by
                          intro endFits
                          apply clean
                          intro r' same
                          rw [found] at same
                          cases same
                          exact ⟨live, disjoint, endFits⟩
                        exact ⟨_, .inconsistentDrop s p limit nh position field first lm fragmented fp f r
                          walked queueable fits found live disjoint bad⟩
              · have absent : s.lookup (key6 p fp) = none := by
                  by_contra no
                  exact room (Or.inl no)
                have full : cfg.slots ≤ s.slots.length := by
                  by_contra no
                  exact room (Or.inr (by omega))
                exact ⟨_, .full s p limit nh position field first lm fragmented fp f walked queueable fits absent full⟩
            · exact ⟨_, .oversizeDrop s p limit nh position field first lm fragmented fp f walked queueable fits⟩
          · have initial : fragOffset p fp = 0 := by by_contra no; exact included (fun h => False.elim (no h))
            have more : fragMore p fp = true := by cases flag : fragMore p fp <;> simp_all
            have missing : headersIncluded cfg p limit fp = false := by cases flag : headersIncluded cfg p limit fp <;> simp_all
            exact ⟨_, .headless s p limit nh position field first lm fragmented fp f walked aligned short initial more missing⟩
      · exact ⟨_, .tooLong s p limit nh position field first lm fragmented fp f walked aligned (by omega)⟩
    · exact ⟨_, .unaligned s p limit nh position field first lm fragmented fp f walked aligned⟩
termination_by (s.slots.length, limit - position)
decreasing_by
  all_goals decreasing_tactic

theorem receive6_ready {cfg : Config} {s after : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (step : Receive6 cfg s p limit nh position field first lm fragmented after)
    (ready : ControlsReady cfg s) : ControlsReady cfg after := by
  induction step with
  | upper => rename_i dispatch; exact dispatch6_ready dispatch ready
  | atomic => rename_i ih; exact ih ready
  | finish => rename_i ih; exact ih ready
  | problem | unaligned | tooLong | headless =>
      simpa only [ControlsReady, Machine.drop, controls_report] using ready
  | _ => exact ready

theorem icmpDrain_quiet {cfg : Config} {s after : Machine} (drain : IcmpDrain cfg s after) :
    after.controls = [] ∧ after.errors = [] := by
  induction drain with
  | done s controls errors => exact ⟨controls, errors⟩
  | control => assumption
  | error => assumption

theorem transition_ready {cfg : Config} {s after : Machine} {message : Message}
    (step : Transition cfg s message after) (ready : ControlsReady cfg s) : ControlsReady cfg after := by
  cases step
  all_goals first
    | (rename_i drain; have quiet := (icmpDrain_quiet drain).1; intro c member; rw [quiet] at member; cases member)
    | exact ready

theorem packet4_total (cfg : Config) (valid : cfg.Valid) (s : Machine)
    (ready : ControlsReady cfg s) (p : List UInt8) (b : LinkCast) :
    ∃ after, Transition cfg s (.packet4 p b) after := by
  obtain ⟨middle, receive⟩ := receive4_total cfg s p b
  obtain ⟨after, drain⟩ := icmpDrain_total cfg valid middle (receive4_ready receive ready)
  exact ⟨after, .packet4 s middle after p b receive drain⟩

theorem packet6_total (cfg : Config) (valid : cfg.Valid) (s : Machine)
    (ready : ControlsReady cfg s) (p : List UInt8) (lm : Bool) :
    ∃ after, Transition cfg s (.packet6 p lm) after := by
  classical
  by_cases ok : WellFormed6 p
  · by_cases addressed : Addressed6 cfg p
    · obtain ⟨middle, receive⟩ := receive6_total cfg valid s p (40 + payloadLength6 p)
        (byteAt p 6) 40 6 true lm false
      obtain ⟨after, drain⟩ := icmpDrain_total cfg valid middle (receive6_ready receive ready)
      exact ⟨after, .packet6 s middle after p lm ok addressed receive drain⟩
    · exact ⟨_, .misaddressed6 s p lm ok addressed⟩
  · exact ⟨_, .malformed6 s p lm ok⟩

private theorem rerouted_rows (cfg : Config) (s : Machine) (ipv6 : Bool)
    (gateway : List UInt8) :
    ∃ rows : List Route, rows.length = s.routes.length ∧
      ∀ e ∈ s.routes.zip rows, Rerouted cfg (s.markFailed ipv6 gateway) ipv6 gateway e.1 e.2 := by
  classical
  let current := s.markFailed ipv6 gateway
  have marked : current.failedGateway ipv6 gateway = true := by
    simp [current, Machine.markFailed, Machine.failedGateway]
  let usable := fun g => Usable cfg current ipv6 g ∧ g ≠ gateway
  have chooseGateway (another : ∃ g ∈ gateways cfg ipv6, g ≠ gateway) : ∃ g, usable g := by
    by_cases working : ∃ g ∈ gateways cfg ipv6, current.failedGateway ipv6 g = false
    · obtain ⟨g, member, active⟩ := working
      refine ⟨g, ⟨member, Or.inl active⟩, ?_⟩
      rintro rfl
      rw [marked] at active
      cases active
    · obtain ⟨g, member, different⟩ := another
      refine ⟨g, ⟨member, Or.inr ?_⟩, different⟩
      intro other owned
      cases h : current.failedGateway ipv6 other
      · exact False.elim (working ⟨other, owned, h⟩)
      · rfl
  have one (r : Route) : ∃ r', Rerouted cfg current ipv6 gateway r r' := by
    unfold Rerouted
    split
    · rename_i failed
      obtain ⟨g, canUse, different⟩ := chooseGateway failed.2.2
      exact ⟨{ r with gateway := g }, rfl, rfl, rfl, different, canUse⟩
    · exact ⟨r, rfl⟩
  let replace := fun r => Classical.choose (one r)
  refine ⟨s.routes.map replace, by simp, ?_⟩
  have related (rows : List Route) :
      ∀ e ∈ rows.zip (rows.map replace), Rerouted cfg current ipv6 gateway e.1 e.2 := by
    induction rows with
    | nil => simp
    | cons r rest ih =>
      intro e member
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at member
      rcases member with rfl | member
      · exact Classical.choose_spec (one r)
      · exact ih _ member
  exact related s.routes

theorem linkFailure_total (cfg : Config) (s : Machine) (failure : StackBoundary.LinkFailure) :
    ∃ after, Transition cfg s (.linkFailure failure) after := by
  by_cases current : s.route failure.ipv6 failure.destination failure.tos = some failure.nextHop
  · obtain ⟨rows, moved⟩ := rerouted_rows cfg s failure.ipv6 failure.nextHop
    exact ⟨_, .linkFailureCurrent s failure rows current moved⟩
  · exact ⟨_, .linkFailureStale s failure current⟩

namespace Interface

theorem Obligations.reachable_ready {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) :
    cfg.Valid ∧ ControlsReady cfg (e.view s) := by
  induction reachable with
  | initial now s valid created =>
    refine ⟨valid, ?_⟩
    rw [initial_eq_start (o.initial cfg now s valid created).1]
    intro c member
    cases member
  | step s after message before stepped ih =>
    refine ⟨ih.1, ?_⟩
    have admitted := o.step_sound cfg s message after before stepped
    generalize e.view after = target at admitted ⊢
    cases admitted with
    | accept action => exact transition_ready action ih.2
    | congested => exact ih.2

theorem Obligations.packet_input {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) (input : LinkInput)
    (taken : e.takes s input.message) :
    ∃ after, e.input s input = some after := by
  obtain ⟨valid, ready⟩ := o.reachable_ready cfg reachable
  apply o.lower_progress cfg reachable input taken
  cases input with
  | ipv4 p b => exact packet4_total cfg valid (e.view s) ready p b
  | ipv6 p lm => exact packet6_total cfg valid (e.view s) ready p lm
  | failure report => exact linkFailure_total cfg (e.view s) report

end Interface

#print axioms packet4_total
#print axioms packet6_total
#print axioms Interface.Obligations.packet_input

end IpSpec
