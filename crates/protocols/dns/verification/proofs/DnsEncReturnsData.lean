import DnsEncReturnsName
import DnsEncWalkOctets

/-! # Checking RDATA on any octets

`rdata_check` reads a record's data by the layout of its TYPE. The data may
be anything the caller holds, so these lemmas say that the check returns on
data of any length and any octets: every run of octets moves the place
forward, and no counter of the layout passes its end. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncReturns

/-- TSIG has ten octets before its MAC and six after it (RFC 8945 4.2); the count of
those read stays below its end. -/
def TailCounted : dns_message.TailRule → Prop
  | .Tsig tsig => tsig.have.val ≤ 9 ∧ (tsig.part ≠ .Head → tsig.have.val ≤ 5)
  | _ => True

/-- The head of an EDNS option has four octets (RFC 6891 6.1.2). -/
def Counted : dns_message.DataRule → Prop
  | .Options head _ _ => head.val ≤ 4
  | .Names _ _ tail _ => TailCounted tail
  | _ => True

@[step]
theorem bitmaps_returns (maps : dns_message.Bitmaps) (octet : U8) :
    dns_message.Bitmaps.byte maps octet ⦃ fun _ => True ⦄ := by
  rw [DnsTail.bitmaps_byte_eq]
  step*

@[step]
theorem params_returns (params : dns_message.SvcParams) (octet : U8) :
    dns_message.SvcParams.byte params octet ⦃ fun _ => True ⦄ := by
  rw [DnsTail.svc_byte_eq]
  step*

@[step]
theorem caa_returns (caa : dns_message.Caa) (octet : U8) :
    dns_message.Caa.byte caa octet ⦃ fun _ => True ⦄ := by
  simp only [DnsTail.caa_byte_eq, DnsTail.ascii_alphanumeric_eq, bind_ok]
  step*

@[step]
theorem tsig_returns (tsig : dns_message.Tsig) (octet : U8) (counted : TailCounted (.Tsig tsig)) :
    dns_message.Tsig.byte tsig octet ⦃ _ next => TailCounted (.Tsig next) ⦄ := by
  simp only [TailCounted] at counted ⊢
  rw [DnsTail.tsig_byte_eq]
  step*

@[step]
theorem tail_byte_returns (tail : dns_message.TailRule) (octet : U8) (counted : TailCounted tail) :
    dns_message.TailRule.byte tail octet ⦃ _ next => TailCounted next ⦄ := by
  rw [DnsTail.tailRule_byte_eq]
  cases tail with
  | Nxt => simp [DnsTail.nxt_byte_eq, TailCounted]
  | Rest | Tsig => step*
  | _ => step*; trivial

theorem naptr_returns (skip left strings octet : U8) (place : Usize) :
    dns_message.DataRule.naptr_byte (.Naptr skip left strings) octet place ⦃ _ next => Counted next ⦄ := by
  rw [DnsChars.dataRule_naptr_byte_eq]
  dsimp only
  generalize (if skip != 0#u8 then _ else _ : U8 × U8 × U8) = state
  obtain ⟨skip, left, strings⟩ := state
  dsimp only
  split
  · cases place.checked_add 1#usize <;>
      simp [Library.result_branch_ok, Library.result_branch_err, Library.result_residual_same,
        dns_message.NameScan.new, Counted, TailCounted]
  · simp [Counted]

theorem a6_returns (octet : U8) (place : Usize) :
    dns_message.DataRule.a6_byte .A6 octet place ⦃ _ next => Counted next ⦄ := by
  rw [DnsChars.dataRule_a6_byte_eq]
  unfold dns_message.NameScan.new
  step* <;> trivial

theorem option_returns (head octet : U8) (length left : U16) (place : Usize) (counted : head.val ≤ 4) :
    dns_message.DataRule.plain_byte (.Options head length left) octet place ⦃ _ next => Counted next ⦄ := by
  rw [DnsChars.dataRule_plain_byte_eq]
  dsimp only [Counted]
  split
  · step*
    split <;> scalar_tac
  · obtain ⟨length, isLength⟩ : ∃ next, (if head = 2#u8 then (core.convert.num.FromU16U8.from octet) <<< 8#i32
        else if head = 3#u8 then ok (length ||| core.convert.num.FromU16U8.from octet) else ok length) = ok next := by
      split_ifs
      · exact (Library.ok_of_spec (U16.ShiftLeft_IScalar_spec _ 8#i32 (by decide) (by decide))).imp fun _ => And.left
      all_goals exact ⟨_, rfl⟩
    rw [isLength, bind_ok]
    step*
    split <;> scalar_tac

theorem characters_returns (left octet : U8) (count place : Usize) (pair : Bool) :
    dns_message.DataRule.plain_byte (.Characters left count pair) octet place ⦃ _ next => Counted next ⦄ := by
  rw [DnsChars.dataRule_plain_byte_eq]
  dsimp only
  split
  · simp [Counted]
  · cases count.checked_add 1#usize <;>
      simp [Library.result_branch_ok, Library.result_branch_err, Library.result_residual_same, Counted]
    split <;> simp

@[step]
theorem plain_byte_returns (rule : dns_message.DataRule) (octet : U8) (place : Usize) (counted : Counted rule) :
    dns_message.DataRule.plain_byte rule octet place ⦃ _ next => Counted next ⦄ := by
  cases rule with
  | Naptr skip left strings =>
    rw [DnsChars.dataRule_plain_byte_eq]
    exact naptr_returns skip left strings octet place
  | A6 =>
    rw [DnsChars.dataRule_plain_byte_eq]
    exact a6_returns octet place
  | Options head length left => exact option_returns head octet length left place counted
  | Characters left count pair => exact characters_returns left octet count place pair
  | Names skip left tail scan =>
    rw [DnsChars.dataRule_plain_byte_eq]
    dsimp only [Counted] at counted ⊢
    step*
  | _ => simp [DnsChars.dataRule_plain_byte_eq, Counted]

@[step]
theorem run_length_returns (rule : dns_message.DataRule) :
    dns_message.DataRule.run_length rule ⦃ fun _ => True ⦄ := by
  rw [DnsChars.dataRule_run_length_eq]
  cases rule with
  | Names skip left tail scan =>
    obtain ⟨_, tailRun, -⟩ := DnsRData.tailRule_run_length_pos tail
    simp only [tailRun]
    split_ifs <;> simp
  | _ => simp

@[step]
theorem skip_returns (rule : dns_message.DataRule) (count : Usize) (counted : Counted rule) :
    dns_message.DataRule.skip rule count ⦃ fun next => Counted next ⦄ := by
  rw [DnsChars.dataRule_skip_eq]
  cases rule with
  | Names skip left tail scan =>
    dsimp only
    split_ifs
    · simpa [Counted] using counted
    · simpa [Counted] using counted
    · cases tail with
      | Tsig => simpa [DnsTail.tailRule_skip_eq, Counted, TailCounted] using counted
      | _ => simp [DnsTail.tailRule_skip_eq, Counted, TailCounted]
  | Naptr => dsimp only; split_ifs <;> simp [Counted]
  | Options => simpa [Counted] using counted
  | _ => simp [Counted]

@[step]
theorem finish_returns (rule : dns_message.DataRule) :
    dns_message.DataRule.finish rule ⦃ fun _ => True ⦄ := by
  rw [DnsChars.dataRule_finish_eq]
  cases rule with
  | Names skip left tail scan =>
    obtain ⟨_, whole⟩ := DnsRData.tail_finish_ok tail
    simp only [whole]
    split_ifs <;> simp
  | _ => step*

@[step]
theorem new_returns (kind group : U16) (length start : Usize) :
    dns_message.DataRule.new kind group length start ⦃ fun rule =>
      ∀ value, rule = .Ok value → Counted value ⦄ := by
  rw [DnsChars.dataRule_new_eq, DnsChars.rdata_layout_eq, bind_ok]
  generalize DnsChars.rdataLayoutSpec kind group = layout
  split_ifs
  case neg =>
    cases layout with
    | none => simp [Counted]
    | some layout =>
      obtain ⟨skip, names, tail, compressed⟩ := layout
      dsimp only
      cases start.checked_add (core.convert.num.FromUsizeU8.from skip) <;> cases tail <;>
        simp [DnsTail.tailRule_new_eq, Library.result_branch_ok, Library.result_branch_err,
          Library.result_residual_same, dns_message.NameScan.new, Counted, TailCounted]
  all_goals simp [Counted]

@[step]
theorem run_returns (walk : dns_message.Walk) (bytes : Slice U8) (stop : Usize) (inside : walk.at.val < stop.val)
    (counted : Counted walk.rule) :
    dns_message.Walk.run walk bytes stop ⦃ done next =>
      Counted next.rule ∧ (done = .Ok () → walk.at.val < next.at.val) ⦄ := by
  unfold dns_message.Walk.run
  step
  step
  simp only [lift, bind_ok]
  generalize isRun : core.cmp.impls.OrdUsize.min _ _ = run
  have few : run.val ≤ stop.val - walk.at.val := by
    rw [← isRun, DnsRData.ord_usize_min_val]
    omega
  step*

@[step]
theorem at_name_returns (rule : dns_message.DataRule) :
    dns_message.DataRule.at_name rule ⦃ fun _ => True ⦄ := by
  rw [DnsChars.dataRule_at_name_eq]
  split <;> simp

@[step]
theorem octets_loop_failed (walk : dns_message.Walk) (bytes : Slice U8) (stop : Usize)
    (error : dns_message.Error) (counted : Counted walk.rule) :
    dns_message.Walk.octets_loop walk bytes stop (some error) ⦃ _ _ _ rule _ _ => Counted rule ⦄ := by
  rw [dns_message.Walk.octets_loop]
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  step*

@[step]
theorem octets_loop_returns (walk : dns_message.Walk) (bytes : Slice U8) (stop : Usize) (counted : Counted walk.rule) :
    dns_message.Walk.octets_loop walk bytes stop none ⦃ _ _ _ rule _ _ => Counted rule ⦄ := by
  rw [dns_message.Walk.octets_loop]
  step*
termination_by stop.val - walk.at.val
decreasing_by grind

@[step]
theorem octets_returns (walk : dns_message.Walk) (bytes : Slice U8) (stop : Usize) (counted : Counted walk.rule) :
    dns_message.Walk.octets walk bytes stop ⦃ _ next => Counted next.rule ⦄ := by
  unfold dns_message.Walk.octets
  step*

@[step]
theorem walk_new_returns (record : dns_message.Record) (bytes : Slice U8) :
    dns_message.Walk.new record bytes ⦃ fun walk => ∀ value, walk = .Ok value → Counted value.rule ⦄ := by
  unfold dns_message.Walk.new fictionet_codec.parse.Span.len
  step*
  rintro _ ⟨⟩
  cases r1 <;> simp_all

@[step]
theorem take_name_returns (walk : dns_message.Walk) (size after : Usize) (counted : Counted walk.rule) :
    dns_message.Walk.take_name walk size after ⦃ fun next => Counted next.rule ⦄ := by
  unfold dns_message.Walk.take_name
  simp only [lift, bind_ok, DnsChars.dataRule_name_taken_eq, dns_message.NameScan.new, ← apply_ite ok]
  split <;> simp_all [Counted]

@[step]
theorem done_returns (walk : dns_message.Walk) (stop : Usize) :
    dns_message.Walk.done walk stop ⦃ fun _ => True ⦄ := by
  unfold dns_message.Walk.done
  step*

@[step]
theorem rdata_check_returns (record : dns_message.Record) (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.rdata_check record bytes chains ⦃ fun _ => True ⦄ := by
  unfold dns_message.rdata_check
  step*
  · cases r <;> simp_all
  obtain ⟨_, _⟩ := val2
  step*
  obtain ⟨_, _⟩ := val3
  step*

@[step]
theorem rdata_walk_returns (record : dns_message.Record) (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.rdata_walk record bytes chains ⦃ fun _ => True ⦄ := by
  unfold dns_message.rdata_walk
  step*
  · cases r <;> simp_all
  obtain ⟨_, _⟩ := val2
  step*
  obtain ⟨_, _⟩ := val3
  step*

end DnsEncReturns
