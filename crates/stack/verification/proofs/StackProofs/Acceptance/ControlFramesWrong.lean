import Ip.Facts.EncodeUnique
import Ip.Facts.Machines
import StackProofs.Acceptance.ControlWrong

/-! # Hosts that send a control message in the wrong order, from or to the wrong place, or with other octets

Five more wrong hosts beside the four of `ControlWrong.lean`, at rest in the same state: one that
sends two answers in the wrong order, one that sends from an address it does not hold, one that hands
its answer to the wrong next hop, one that changes an octet of the message between making and sending
it, and one that asks the link for another type of service. No record explains them, whatever the
rest of the frame is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerTop.SentTwice
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- A refused datagram, as the transports hand it back. -/
structure Refusal where
  packet : List UInt8
  link : StackBoundary.LinkCast
  why : HandBack

abbrev Refusal.handed (r : Refusal) : Whole.FromTransport := .handBack r.packet r.link r.why

/-- IP's answer to a refused datagram by the rules, at the addresses of `st`. -/
def Answer (c₀ : Config) (st : IpEvolvedState) (r : Refusal) (owe : List StackBoundary.Frame) : Prop :=
  (∃ cfg, cfg.local4 = (st.hostConfig c₀).local4 ∧ HandBack4 cfg st.q.paths r.packet r.link r.why owe) ∧
  ∀ f ∈ owe, version f.bytes ≠ 6 ∧ ∃ taken now, taken.v4 = none ∧
    OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) taken) st.tried4 st.routes6 st.q.paths now
      (key4 f.bytes) f.nextHop

private theorem rules_above (H : Whole.Hosts) (ev : Whole.Ev) : ((rules H).above ev).length ≤ 1 := by
  cases ev with
  | refused lost => cases lost <;> first | exact Nat.zero_le _ | exact Nat.le_refl 1
  | _ => first | exact Nat.zero_le _ | exact Nat.le_refl 1

theorem above_one {c₀ : Config} (e : IpNativeRoutedEv) : (ipNativeRoutedAbove c₀ e).length ≤ 1 := by
  cases e with
  | orderedExpire4 | routedRedirect4 => exact Nat.zero_le _
  | inHost _ ev => exact rules_above _ ev
  | evolved ev =>
    cases ev with
    | commit | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent | configuredExpire4 | configuredReconfig6 => exact Nat.zero_le _
    | setting ev => cases ev <;> first | exact Nat.zero_le _ | exact Nat.le_refl 1
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => exact rules_above _ ev

/-- A host that takes no address but its own answers as itself. -/
theorem asItself {c₀ : Config} {st : IpEvolvedState} {at_ : U64} {taken : TakenAddress} {datagram : Option (List UInt8)}
    (own : st.anyIp = false) (taking : st.Taking c₀ at_ taken datagram) : taken.v4 = none := by
  cases h : taken.v4 with
  | none => rfl
  | some a =>
    have := (taking.v4 a h).1
    simp [IpEvolvedState.takes4, own] at this

/-- The settings an event that hands a datagram back is judged at have the host's own addresses. -/
theorem handedAnswer {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {past : List Nat} {r : Refusal}
    (step : IpNativeRoutedStep c₀ st e st') (crosses : insideOnly e = false) (above : ipNativeRoutedAbove c₀ e = [r.handed])
    (explained : Explained c₀ past st e) (routed : RoutedOwn c₀ st st' e) (settings : KeepsSettings e)
    (kept : refusalOf e = none) (own : st.anyIp = false) (v4 : version r.packet = 4) :
    ∃ owe, Answer c₀ st r owe ∧ ipNativeRoutedDown c₀ e = [] ∧
      st' = { st with q := { st.q with owed := st.q.owed ++ owe } } := by
  obtain ⟨now, owe, _, known, _, down, rfl⟩ := handedBack step crosses above explained settings kept v4
  have none_ : (takenIn e).v4 = none ∧ ∃ cfg, cfg.local4 = (st.hostConfig c₀).local4 ∧
      HandBack4 cfg st.q.paths r.packet r.link r.why owe := by
    cases e with
    | orderedExpire4 | routedRedirect4 => cases known
    | inHost => cases crosses
    | evolved ev =>
      obtain ⟨step, -, -⟩ := step
      cases ev with
      | commit | setting | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent | configuredExpire4 => cases known
      | configuredReconfig6 => exact absurd above.symm (List.cons_ne_nil _ _)
      | routedWrap4 =>
        obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; cases known
      | routedWrap6 =>
        obtain ⟨_, _, _, _, rfl, -⟩ := step; cases known
      | normal ev =>
        injection known with known; subst known
        obtain ⟨⟨-, _, ⟨_, ⟨owes, rfl⟩, -⟩, -⟩, -⟩ := step
        exact ⟨rfl, _, rfl, owes⟩
      | routed ev =>
        injection known with known; subst known
        obtain ⟨-, -, -, -, -, _, ⟨_, ⟨owes, rfl⟩, -⟩, -⟩ := step
        exact ⟨rfl, _, rfl, owes⟩
      | taken ev =>
        injection known with known; subst known
        obtain ⟨-, -, -, taking, -, -, _, ⟨_, ⟨owes, rfl⟩, -⟩, -⟩ := step
        have none_ := asItself own taking
        refine ⟨none_, _, ?_, owes⟩
        funext a
        simp [hostConfigTaking, hostConfigWithStatic, TakenAddress.names4, none_]
  obtain ⟨none_, cfg, addresses, owes⟩ := none_
  refine ⟨owe, ⟨⟨cfg, addresses, owes⟩, fun f mem => ?_⟩, down, rfl⟩
  have not6 : version f.bytes ≠ 6 := owes4 owes f mem
  obtain ⟨now, -, _, rfl | ⟨six, -⟩, hop⟩ := routed (by rw [known]; exact Option.some_ne_none _) owe rfl f mem
  swap
  · exact absurd six not6
  rw [seenBy, crosses, ite_eq_right Bool.false_ne_true, ite_eq_right not6] at hop
  exact ⟨not6, _, now, none_, hop⟩

/-- A host at rest is handed refused IPv4 datagrams, one after the other: what it sent and what it
still owes are the answers to them, in that order. -/
theorem inOrder {c₀ : Config} {st₀ st : IpEvolvedState} {log : List IpNativeRoutedEv} {last : Turning} {all : List Refusal}
    (run : ControlRun c₀ (· = st₀) log st) (turns : Rfc.Runs (· = Turning.none) (Turn c₀) log last)
    (foreign : ∀ r ∈ all, ∀ {st}, SameHost st₀ st → ∀ now, ¬ st.ToSelf c₀ now (sender r.packet)) (owed : st₀.q.owed = [])
        (none : st₀.q.reasm = [])
    (settled : st₀.due = []) (own : st₀.anyIp = false) (v4 : ∀ r ∈ all, version r.packet = 4)
    (below : ∀ e ∈ log, ipNativeRoutedBelow c₀ e = []) (settings : ∀ e ∈ log, KeepsSettings e)
    (kept : ∀ e ∈ log, refusalOf e = .none) (above : log.flatMap (ipNativeRoutedAbove c₀) = all.map (·.handed)) :
    SameHost st₀ st ∧ ∃ answers sent,
      List.Forall₂ (fun r owe => ∃ st₁, SameHost st₀ st₁ ∧ Answer c₀ st₁ r owe) all answers ∧
      log.flatMap (ipNativeRoutedDown c₀) = sent.map .frame ∧ sent ++ st.q.owed = answers.flatten ∧
      last = .none := by
  induction run generalizing all last with
  | nil made =>
    subst made
    obtain rfl := List.map_eq_nil_iff.mp above.symm
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, none⟩, [], [], .nil, rfl, by simp [owed], nothing_turns turns⟩
  | @next log st st' e run step explained routed _ ih =>
    have below' := fun e h => below e (List.mem_append_left _ h)
    have settings' := fun e h => settings e (List.mem_append_left _ h)
    have kept' := fun e h => kept e (List.mem_append_left _ h)
    have here_ := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨_, first, turn⟩ := runs_last turns
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at above ⊢
    obtain ⟨before, here, rfl, early, now⟩ := List.append_eq_map_iff.mp above
    obtain ⟨still, answers, sent, each, down, split, rfl⟩ := ih first (fun r h => foreign r (List.mem_append_left _ h))
      (fun r h => v4 r (List.mem_append_left _ h)) below' settings' kept' early.symm
    have owes {f} (mem : f ∈ answers.flatten) : ∃ r ∈ before, version f.bytes ≠ 6 ∧ (frameKey f).destination = sender r.packet := by
      obtain ⟨owe, isAnswer, mem⟩ := List.mem_flatten.mp mem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp isAnswer
      have there : i < before.length := by rw [each.length_eq]; exact hi
      obtain ⟨_, _, ⟨_, _, owes⟩, each⟩ := each.get there hi
      exact ⟨_, List.getElem_mem there, (each f mem).1, answer_to owes f mem⟩
    have away : ∀ f ∈ st.q.owed, ∀ now, ¬ st.ToSelf c₀ now (frameKey f).destination := fun f mem now => by
      obtain ⟨r, asked, -, to_⟩ := owes (split ▸ List.mem_append_right _ mem)
      rw [to_]; exact foreign r (List.mem_append_left _ asked) still now
    have short := above_one (c₀ := c₀) e
    rw [← now, List.length_map] at short
    match here, short with
    | [], _ =>
      obtain ⟨crosses, over⟩ := on_link step turn away (.inl now.symm)
      obtain ⟨more, moves⟩ := quiet step crosses ⟨below e here_, now.symm, settings e here_⟩ still.book.reasm (still.due.trans settled)
      obtain ⟨gone, out, split'⟩ := drained (fun f mem => (owes mem).choose_spec.2.1) split.symm moves
      exact ⟨still.trans more, answers, sent ++ gone, by rwa [List.append_nil], by simp [down, out], split'.symm, over⟩
    | [r], _ =>
      have mine : st.anyIp = false := by rw [still.rest]; exact own
      obtain ⟨crosses, over⟩ := on_link step turn away (.inr ⟨_, _, _, now.symm⟩)
      obtain ⟨owe, answer, out, rfl⟩ := handedAnswer step crosses now.symm explained routed (settings e here_) (kept e here_) mine
        (v4 r (List.mem_append_right _ (List.mem_singleton_self r)))
      exact ⟨still.owing _, answers ++ [owe], sent, List.rel_append each (.cons ⟨st, still, answer⟩ .nil),
        by simp [down, out], by simp [← split], over⟩

/-! ## What an answer of the host at rest looks like -/

theorem natBytes_injective {a b : BitVec 32} (h : natBytes 4 a.toNat = natBytes 4 b.toNat) : a = b := by
  have h := congrArg (fun octets => be32 (octets ++ []) 0) h
  simp only [FictionetSpec.Ip.Host.Witness.be32_natBytes] at h
  have := a.isLt; have := b.isLt
  exact BitVec.eq_of_toNat_eq (by omega)

/-- Every frame of an answer of the host at rest is from its own address to the sender, handed to the
sender itself, with the type of service its header names. -/
theorem answer_frame {c₀ : Config} {st : IpEvolvedState} {r : Refusal} {owe : List StackBoundary.Frame}
    {last : UInt8} (still : SameHost host st) (answer : Answer c₀ st r owe)
    (from_ : BitVec.ofNat 32 (v4Src (datagram4 r.packet)) = addr4 [10, 0, 0, last]) (near : last = 8 ∨ last = 9) :
    ∀ f ∈ owe, source4 f.bytes = [10, 0, 0, 2] ∧ destination4 f.bytes = [10, 0, 0, last] ∧
      f.nextHop = [10, 0, 0, last] ∧ f.tos = v4Tos f.bytes := by
  intro f mem
  obtain ⟨⟨cfg, addresses, owes⟩, hops⟩ := answer
  obtain ⟨-, taken, now, none_, hop⟩ := hops f mem
  obtain ⟨d, carry, held, to_⟩ := answer_carries owes f mem
  obtain ⟨source, destination, tos, -⟩ := carried_reads carry
  have mine : source4 f.bytes = [10, 0, 0, 2] := by
    rw [addresses, still.rest, source] at held
    have : (source4 f.bytes == natBytes 4 (167772162#u32 : U32).val || false) = true := held
    rw [Bool.or_false, beq_iff_eq] at this
    exact this
  have its : destination4 f.bytes = [10, 0, 0, last] := by
    rw [← destination, to_, sender, from_]
    exact natBytes_addr4 _ rfl
  refine ⟨mine, its, ?_, tos⟩
  have direct_ : direct (hostConfigTaking (st.hostConfig c₀) taken) false (source4 f.bytes) (destination4 f.bytes) = true := by
    rw [mine, its, still.rest]
    obtain ⟨v4, _, _⟩ := taken
    cases none_
    rcases near with rfl | rfl <;> rfl
  generalize f.nextHop = hop_ at hop
  cases hop with
  | onLink => exact its
  | cached _ remote | static4 _ _ remote | byDefault _ remote => exact absurd (direct_.symm.trans remote) (by decide)
  | static6 _ v6 => cases v6

/-! ## The octets of the message -/

/-- The first `n` octets of a Port Unreachable that quotes `orig`, under a checksum of their own. -/
def portError (orig : List UInt8) (n : Nat) : List UInt8 :=
  withChecksum ((3 :: 3 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: orig).take n) 2

theorem withChecksum_length (b : List UInt8) :
    4 ≤ (withChecksum b 2).length ∧ (4 ≤ b.length → (withChecksum b 2).length = b.length) := by
  simp only [withChecksum, overwrite, natBytes, List.length_append, List.length_take, List.length_drop,
    List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

/-- The octets at the place of the checksum do not count. -/
theorem withChecksum_any (c d : UInt8) (tail : List UInt8) (n : Nat) (long : 4 ≤ n) :
    withChecksum ((3 :: 3 :: c :: d :: tail).take n) 2 = withChecksum ((3 :: 3 :: 0 :: 0 :: tail).take n) 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' long
  rfl

/-- The octets of what `rfc/ip` allows as a Port Unreachable that quotes the start of `orig`. -/
theorem message_octets {orig m q : List UInt8} (one : Icmp4Encodes (.destinationUnreachable 3 none q) m)
    (quote : q <+: orig) : ∃ c d, m = (3 :: 3 :: c :: d :: 0 :: 0 :: 0 :: 0 :: orig).take m.length ∧
      m = withChecksum m 2 ∧ 8 ≤ m.length := by
  have shape {m q : List UInt8} (h : Icmp4Encodes (.destinationUnreachable 3 none q) m) :
      ∃ c d, m = 3 :: 3 :: c :: d :: 0 :: 0 :: 0 :: 0 :: q := by
    obtain ⟨-, meaning, -, unused, -, -⟩ := h
    by_cases short : m.length < icmp4MinLength (icmpType m)
    · exact absurd ((ite_eq_left short).symm.trans meaning) (by simp)
    replace meaning := (ite_eq_right short).symm.trans meaning
    by_cases three : icmpType m = 3
    · rw [three] at meaning short
      have long : 8 ≤ m.length := Nat.not_lt.mp short
      have meaning : some (Icmp4Message.destinationUnreachable (BitVec.ofNat 8 (icmpCode m))
          (if icmpCode m = 4 then some (BitVec.ofNat 16 (be16 m 6)) else none) (m.drop 8)) = some _ := meaning
      injection meaning with meaning
      injection meaning with code none_ rest
      match m, long with
      | a :: b :: c :: d :: e :: f :: g :: h :: tail, _ =>
        have ha : a.toNat = 3 := three
        have hb : b.toNat = 3 := by
          have code : (BitVec.ofNat 8 b.toNat).toNat = 3 := congrArg BitVec.toNat code
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt] at code
        have zero (k : Nat) (mem : k ∈ [4, 5, 6, 7]) := by
          have own : icmpCode (a :: b :: c :: d :: e :: f :: g :: h :: tail) = 3 := hb
          rw [three, own] at unused
          exact unused k mem
        have e0 := zero 4 (by decide)
        have f0 := zero 5 (by decide)
        have g0 := zero 6 (by decide)
        have h0 := zero 7 (by decide)
        simp only [byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at e0 f0 g0 h0
        refine ⟨c, d, ?_⟩
        rw [show a = 3 from UInt8.toNat_inj.mp ha, show b = 3 from UInt8.toNat_inj.mp hb, show e = 0 from UInt8.toNat_inj.mp e0,
          show f = 0 from UInt8.toNat_inj.mp f0, show g = 0 from UInt8.toNat_inj.mp g0, show h = 0 from UInt8.toNat_inj.mp h0]
        exact congrArg (fun q => 3 :: 3 :: c :: d :: 0 :: 0 :: 0 :: 0 :: q) (show tail = q from rest)
    · rw [ite_eq_right three] at meaning
      repeat' split at meaning
      all_goals injection meaning with meaning; cases meaning
  obtain ⟨c, d, eq⟩ := shape one
  refine ⟨c, d, ?_, one.2.2.1, by rw [eq]; simp⟩
  rw [eq]
  simp only [List.length_cons, List.take_succ_cons]
  rw [← List.prefix_iff_eq_take.mp quote]

/-- An error about `orig`, whole or with its quote cut, is fixed by its length. -/
theorem error_octets {orig : List UInt8} {limit : Nat} {full out : Ipv4Datagram} {q : List UInt8}
    (one : Icmp4Encodes (.destinationUnreachable 3 none q) full.payload) (quote : q <+: orig)
    (cut : out = full ∨ QuoteCut limit orig full out) (fits : out.payload.length + 20 ≤ limit) :
    out.payload = portError orig out.payload.length := by
  obtain ⟨c, d, octets, sum, long⟩ := message_octets one quote
  rcases cut with rfl | ⟨small, -, payload, -⟩
  · unfold portError
    rw [← withChecksum_any c d _ _ (by omega), ← octets]
    exact sum
  · obtain ⟨least, same⟩ := withChecksum_length (full.payload.take (limit - 20))
    rw [← payload] at least same
    have length : out.payload.length = min (limit - 20) full.payload.length := by
      rw [same (by rw [List.length_take]; omega), List.length_take]
    have start : full.payload.take (limit - 20) =
        (3 :: 3 :: c :: d :: 0 :: 0 :: 0 :: 0 :: orig).take out.payload.length := by
      rw [length]
      conv_lhs => rw [octets]
      exact List.take_take ..
    unfold portError
    rw [← withChecksum_any c d _ _ least, ← start]
    exact payload

/-! ## The wrong hosts -/

theorem answers_of {c₀ : Config} {all : List Refusal} {sent : List StackBoundary.Frame}
    (recorded : Recorded c₀ host (all.map (·.handed)) sent) (v4 : ∀ r ∈ all, version r.packet = 4)
    (from_ : ∀ r ∈ all, ∃ last ≠ 2, sender r.packet = [10, 0, 0, last]) :
    ∃ answers, List.Forall₂ (fun r owe => ∃ st, SameHost host st ∧ Answer c₀ st r owe) all answers ∧ sent = answers.flatten := by
  obtain ⟨log, st, run, ⟨_, turns, -⟩, below, settings, kept, above, down, empty⟩ := recorded
  obtain ⟨-, answers, out, each, down', split, -⟩ := inOrder run turns (fun r mem _ still now => by
    obtain ⟨last, other, is⟩ := from_ r mem
    rw [is]; exact not_its_own still other now) rfl rfl rfl rfl v4 below settings kept above
  rw [down] at down'
  have : sent = out := List.map_injective_iff.mpr (fun a b h => by injection h) down'
  exact ⟨answers, each, by rw [this, ← split, empty, List.append_nil]⟩

abbrev firstAsked : Refusal := ⟨toClosedPort, .unicast, .noPort⟩

/-- A UDP datagram from 10.0.0.8 to the same port. -/
abbrev secondAsked : Refusal where
  packet := [0x45, 0, 0, 32, 0, 0, 0, 0, 64, 17, 0x66, 0xc4, 10, 0, 0, 8, 10, 0, 0, 2, 0x9c, 0x40, 0, 9, 0, 12, 0, 0, 1, 2, 3, 4]
  link := .unicast
  why := .noPort

/-- A host that answers the first sender after the second. -/
theorem swapped_refuted {c₀ : Config} {f g : StackBoundary.Frame} (one : destination4 f.bytes = [10, 0, 0, 9])
    (two : destination4 g.bytes = [10, 0, 0, 8]) : ¬ Recorded c₀ host [firstAsked.handed, secondAsked.handed] [g, f] := by
  intro recorded
  obtain ⟨answers, each, sent⟩ := answers_of (all := [firstAsked, secondAsked]) recorded
    (by simp [version, toClosedPort, byteAt]) (by simpa using ⟨⟨9, by decide, by decide⟩, 8, by decide, by decide⟩)
  match answers, each with
  | [owe, owe'], .cons ⟨_, still, answer⟩ (.cons ⟨_, still', answer'⟩ .nil) =>
    have here := answer_frame (last := 9) still answer (by decide) (by decide)
    have there := answer_frame (last := 8) still' answer' (by decide) (by decide)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at sent
    cases owe with
    | nil =>
      have := (there f (by rw [← List.nil_append owe', ← sent]; simp)).2.1
      rw [one] at this
      exact absurd this (by decide)
    | cons h rest =>
      injection sent with same _
      have := (here h (List.mem_cons_self ..)).2.1
      rw [← same, two] at this
      exact absurd this (by decide)

/-- What a host that answers the refused datagram with one frame sends. -/
theorem one_answer {c₀ : Config} {f : StackBoundary.Frame} (recorded : Recorded c₀ host [refused] [f]) :
    (source4 f.bytes = [10, 0, 0, 2] ∧ destination4 f.bytes = [10, 0, 0, 9] ∧ f.nextHop = [10, 0, 0, 9] ∧
      f.tos = v4Tos f.bytes) ∧
    payload4 f.bytes = portError (datagram4 toClosedPort) (payload4 f.bytes).length := by
  obtain ⟨answers, each, sent⟩ := answers_of (all := [firstAsked]) recorded (by simp [version, toClosedPort, byteAt])
    (by simpa using ⟨9, by decide, by decide⟩)
  match answers, each with
  | [owe], .cons ⟨_, still, answer⟩ .nil =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at sent
    subst sent
    refine ⟨answer_frame still answer (by decide) (by decide) f (List.mem_singleton_self f), ?_⟩
    obtain ⟨⟨cfg, -, owes⟩, -⟩ := answer
    rcases owes with h | ⟨full, out, x, cut, carries, -, -, -, -, -, -, -, -, -, -, encodes, message, quote⟩
    · cases h
    obtain ⟨-, -, q, rfl⟩ := message
    obtain ⟨same, fits⟩ : out.payload = payload4 f.bytes ∧
        out.payload.length + 20 ≤ min cfg.mtu4 (‹IpEvolvedState›.q.paths.sendLimit cfg (key4Datagram full)) := by
      rcases carries with ⟨g, h, carry, room⟩ | ⟨-, dgs, parts, len, all⟩
      · injection h with h; subst h
        exact ⟨(carried_reads carry).2.2.2.1, (carried_reads carry).2.2.2.2.trans room⟩
      · match dgs, len with
        | [d], _ =>
          have whole : d.payload = out.payload := by simpa using parts.2.2.2.2.1
          obtain ⟨carry, room⟩ := all (d, f) (by simp)
          rw [← whole]
          exact ⟨(carried_reads carry).2.2.2.1, (carried_reads carry).2.2.2.2.trans room⟩
    rw [← same]
    exact error_octets encodes quote.1 cut fits

/-- A host that sends from an address it does not hold. -/
theorem foreignSource_refuted {c₀ : Config} {f : StackBoundary.Frame} (wrong : source4 f.bytes ≠ [10, 0, 0, 2]) :
    ¬ Recorded c₀ host [refused] [f] := fun recorded => wrong (one_answer recorded).1.1

/-- A host that hands its answer to another than the sender, who is on its own network. -/
theorem answersByWrongHop_refuted {c₀ : Config} {f : StackBoundary.Frame} (wrong : f.nextHop ≠ [10, 0, 0, 9]) :
    ¬ Recorded c₀ host [refused] [f] := fun recorded => wrong (one_answer recorded).1.2.2.1

/-- A host that asks the link for another type of service than the header names. -/
theorem wrongTos_refuted {c₀ : Config} {f : StackBoundary.Frame} (wrong : f.tos ≠ v4Tos f.bytes) :
    ¬ Recorded c₀ host [refused] [f] := fun recorded => wrong (one_answer recorded).1.2.2.2

/-- A host that changes any octet of the ICMP message between making it and sending it. -/
theorem garbled_refuted {c₀ : Config} {f g : StackBoundary.Frame} (made : Recorded c₀ host [refused] [f])
    (long : (payload4 f.bytes).length = (payload4 g.bytes).length) (changed : payload4 f.bytes ≠ payload4 g.bytes) :
    ¬ Recorded c₀ host [refused] [g] := by
  intro sent
  exact changed ((one_answer made).2.trans ((congrArg _ long).trans (one_answer sent).2.symm))

end StackAccept

#print axioms StackAccept.swapped_refuted
#print axioms StackAccept.foreignSource_refuted
#print axioms StackAccept.answersByWrongHop_refuted
#print axioms StackAccept.wrongTos_refuted
#print axioms StackAccept.garbled_refuted
