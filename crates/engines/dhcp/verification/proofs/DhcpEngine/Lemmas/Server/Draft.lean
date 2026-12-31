import FictionetEngineDhcp
import DhcpEngine.Record.Server.View
import DhcpEngine.Lemmas.Server.Step
import DhcpValues
import DhcpEncodeBase
import DhcpEncodeValidate
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Select.EntriesMax
import DhcpEngine.Effect.Server.Select.DraftNew
import DhcpEngine.Effect.Server.Select.DraftPush
import DhcpEngine.Effect.Server.Request.OctetsValue
import DhcpEngine.Effect.Server.Reply.WordOctets
import DhcpEngine.Effect.Server.Reply.Controls
import DhcpEngine.Effect.Server.Reply.Closing
import DhcpEngine.Effect.Server.Select.AddressOctets

/-! # A reply's draft (`crates/engines/dhcp/src/server/select.rs`, `reply.rs`)

A `Draft` holds the options of a reply being built: `count` entries whose
values lie in the first `used` octets of `values`. `itemsOf` reads it as the
list of (code, value) pairs it holds, in order; `DraftOk` is what every
draft the server builds keeps. `push_spec`: `Draft::push` appends one pair
exactly when there is an entry and room for the value, and changes nothing
otherwise. `controls_spec` and `closing_spec` are the control options every
reply carries (message type, server identifier; client identifier and
message). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

namespace DhcpServerDraft

/-! ## Octets of words -/

/-- `address_octets` is `word_octets`. -/
theorem address_octets_spec (a : U32) :
    ∃ w, server.select.address_octets a = ok w ∧ octs w.val = DhcpHostDefaults.wordBytes (ip a) :=
  ⟨_, address_octets_eq a, wordOctets_octs a⟩

/-- `Octets::value`: the value's octets in the joined-value arena. -/
theorem value_spec (o : server.request.Octets) (j : Slice U8)
    (h : o.start.val + o.length.val ≤ j.val.length) :
    ∃ s, server.request.Octets.value o j = ok s ∧ s.val = DhcpServerStep.valueOf j.val o :=
  DhcpServerReq.value_eq o j h

theorem valueOf_length (o : server.request.Octets) (j : List U8)
    (h : o.start.val + o.length.val ≤ j.length) :
    (DhcpServerStep.valueOf j o).length = o.length.val := by
  simp [DhcpServerStep.valueOf]; omega

/-! ## Control options -/

/-- `controls`: the message type (53) and the server identifier (54). -/
theorem controls_spec (d : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (hd : DraftOk d) :
    ∃ b d', server.reply.controls d answer own = ok (b, d') ∧ DraftOk d' ∧
      (b = true → ∃ w, octs w = DhcpHostDefaults.wordBytes (ip own) ∧
        itemsOf d' = itemsOf d ++ [(53#u8, [typeOctet answer]), (54#u8, w)]) ∧
      (d.count.val + 2 ≤ 160 → d.used.val + 5 ≤ 548 →
        b = true ∧ d'.count.val = d.count.val + 2 ∧ d'.used.val = d.used.val + 5) := by
  obtain ⟨d1, hp1, hd1, ⟨hi1, hn1⟩⟩ := push_spec d 53#u8
    (Array.to_slice (Array.make 1#usize [typeOctet answer])) hd
  have hl1 : (Array.to_slice (Array.make 1#usize [typeOctet answer])).val = [typeOctet answer] := by
    simp [Array.to_slice]
  rw [hl1] at hi1 hn1
  simp only [hl1, List.length_singleton] at hi1 hn1 hp1
  by_cases c1 : d.count.val < 160 ∧ 1 + d.used.val ≤ 548
  · rw [decide_eq_true c1] at hp1
    rw [ite_eq_left c1] at hi1
    obtain ⟨hc1, hu1⟩ := hn1 c1
    have hw := word_octets_eq own
    have hwv := wordOctets_octs own
    generalize wordOctets own = w at hw hwv
    rw [controls_room d d1 answer own w hp1 hw]
    obtain ⟨d2, hp2, hd2, ⟨hi2, hn2⟩⟩ := push_spec d1 54#u8 (Array.to_slice w) hd1
    have hw4 : (Array.to_slice w).val = w.val := by simp [Array.to_slice]
    have hwl : w.val.length = 4 := by simp
    rw [hw4, hwl] at hi2 hn2
    refine ⟨_, d2, hp2, ⟨hd2, fun hb => ?_, fun hc hu => ?_⟩⟩
    · refine ⟨w.val, hwv, ?_⟩
      have hc2 := of_decide_eq_true hb
      rw [hw4, hwl] at hc2
      rw [hi2, ite_eq_left hc2, hi1]; simp
    · have hc2 : d1.count.val < 160 ∧ 4 + d1.used.val ≤ 548 := ⟨by omega, by omega⟩
      obtain ⟨h1, h2⟩ := hn2 hc2
      exact ⟨decide_eq_true (by rw [hw4, hwl]; exact hc2), by omega, by omega⟩
  · rw [decide_eq_false c1] at hp1
    rw [controls_full d d1 answer own hp1]
    refine ⟨false, d1, rfl, ⟨hd1, fun h => absurd h (by simp), fun hc hu => absurd
        ⟨by omega, by omega⟩ c1⟩⟩

/-- The 'message' option's text: "NAK" in a DHCPNAK, "OK" otherwise (RFC 2131
Table 3). -/
def msgText : server.reply.Answer → List U8
  | .Nak => [78#u8, 65#u8, 75#u8]
  | _ => [79#u8, 75#u8]

/-- The options `closing` adds: the client identifier when the request
carries one (RFC 6842 section 3), then the message. -/
def closingItems (r : server.request.Request) (j : List U8) (answer : server.reply.Answer) :
    List (U8 × List U8) :=
  (if r.client_id.present then [(61#u8, DhcpServerStep.valueOf j r.client_id)]
    else []) ++ [(56#u8, msgText answer)]

/-- `closing`: the client identifier, unaltered, and the message. -/
theorem closing_spec (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (hd : DraftOk d)
    (hin : r.client_id.start.val + r.client_id.length.val ≤ j.val.length) :
    ∃ b d', server.reply.closing d r j answer = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf d ++ closingItems r j.val answer) ∧
      (d.count.val + 2 ≤ 160 → d.used.val + r.client_id.length.val + 3 ≤ 548 → b = true) := by
  have hms : (msgSlice answer).val = msgText answer := by cases answer <;> rfl
  have hml : (msgText answer).length ≤ 3 := by cases answer <;> simp [msgText]
  cases hpr : r.client_id.present
  · rw [closing_absent d r j answer hpr]
    obtain ⟨d1, hp1, hd1, ⟨hi1, -⟩⟩ := push_spec d 56#u8 (msgSlice answer) hd
    rw [hms] at hi1
    refine ⟨_, d1, hp1, ⟨hd1, fun hb => ?_, fun h1 h2 => ?_⟩⟩
    · have c : d.count.val < 160 ∧ (msgText answer).length + d.used.val ≤ 548 := by
        rw [hms] at hb; simpa using hb
      rw [hi1, ite_eq_left c]; simp [closingItems, hpr]
    · rw [hms]; simp only [decide_eq_true_eq]; omega
  · obtain ⟨cs, hcs, hcsv⟩ := value_spec r.client_id j hin
    obtain ⟨d1, hp1, hd1, ⟨hi1, hn1⟩⟩ := push_spec d 61#u8 cs hd
    have hcl' : cs.val.length = r.client_id.length.val := by
      rw [hcsv]; exact valueOf_length _ _ hin
    by_cases c1 : d.count.val < 160 ∧ cs.val.length + d.used.val ≤ 548
    · rw [decide_eq_true c1] at hp1
      rw [closing_present d d1 r j cs answer hpr hcs hp1]
      obtain ⟨hc1, hu1⟩ := hn1 c1
      obtain ⟨d2, hp2, hd2, ⟨hi2, -⟩⟩ := push_spec d1 56#u8 (msgSlice answer) hd1
      rw [hms] at hi2
      refine ⟨_, d2, hp2, ⟨hd2, fun hb => ?_, fun h1 h2 => ?_⟩⟩
      · have c2 : d1.count.val < 160 ∧ (msgText answer).length + d1.used.val ≤ 548 := by
          rw [hms] at hb; simpa using hb
        rw [hi2, ite_eq_left c2, hi1, ite_eq_left c1, hcsv]
        simp [closingItems, hpr]
      · rw [hms]; simp only [decide_eq_true_eq]; omega
    · rw [decide_eq_false c1] at hp1
      rw [closing_full d d1 r j cs answer hpr hcs hp1]
      exact ⟨false, d1, rfl, ⟨hd1, fun h => absurd h (by simp),
        fun h1 h2 => absurd ⟨by omega, by omega⟩ c1⟩⟩

end DhcpServerDraft
