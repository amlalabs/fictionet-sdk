import RfcFormTcpCalls.HostSackedSkip
import TcpLayer.Inv.TopInv.SynLeads
import RfcFormTcpCalls.OwedResets
import TcpLayer.Lemmas.Cookie.OwnRebuilt

/-! # A step that hands nothing down sends no text and opens no connection

A segment is handed down with its event, a reset that is owed carries no text (`OwedResets`), and the
<SYN,ACK> rebuilt from a cookie carries none (RFC 4987 section 3.6). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {log es : List (CallsEv Message)}
  {cs : Nat → List (Inc Message)}

/-- A segment that a connection sends is handed down for the connection's pair. -/
private theorem sent_on_pair {all : List (HostEv Message)} (reads : HostReads cfgOf secret tolPpm cfg all cs cookies)
    {nm : Nat} {x : Tagged Message} (here : .conn nm x ∈ all) {t : Tx} {m : SendMore} (sent : x.ev = .entry (.sent t m)) :
    ∃ p, x.pair = some p := by
  obtain ⟨k, own⟩ := List.mem_iff_getElem?.mp (TcpLayerCookie.mem_subLog_of_conn_mem' here)
  obtain ⟨_, -, tag⟩ := (reads.1 nm (mem_names_of_conn_mem here)).2.2.2.2.2.2.2.1 k x own
  obtain ⟨_, _, _⟩ := x
  cases sent
  exact ⟨_, tag.2.1 rfl⟩

/-- Text on a connection is in a segment handed down for the connection's pair. -/
private theorem text_on_pair {all : List (HostEv Message)} (reads : HostReads cfgOf secret tolPpm cfg all cs cookies)
    {nm : Nat} {x : Tagged Message} (here : .conn nm x ∈ all) (sends : (entries [x.ev]).any Entry.sendsText = true) :
    ∃ p t m, x.pair = some p ∧ x.ev = .entry (.sent t m) := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp here
  have paired {t m} := sent_on_pair reads here (t := t) (m := m)
  obtain ⟨pair, opens, ev⟩ := x
  cases ev with
  | entry e =>
    cases e with
    | sent t m => exact (paired rfl).imp fun _ pair => ⟨t, m, pair, rfl⟩
    | _ => cases sends
  | rebuilt e =>
    obtain ⟨openings, others⟩ := reads.2.cookieOpensOk
    rcases others i nm _ e at_ rfl with ⟨_, _, rfl⟩ | ⟨s, sm, rfl, pos, y, r, m, before, opened⟩
    · cases sends
    · obtain ⟨_, _, net, s', _, _, _, _, _, _, _, -, -, -, next, -, -, -, -, -, -, -, -, -, -, seg, -⟩ :=
        openings _ nm y r m before opened
      rw [Nat.sub_add_cancel pos, at_] at next
      cases next
      simp [entries, Entry.sendsText, seg, Cookie.rebuiltSynAck, WireRoundTrip.sent] at sends
  | _ => cases sends

theorem sendsNoText_of_down (reads : HostReads cfgOf secret tolPpm cfg (toHostLog (log ++ es)) cs cookies)
    (resets : OwedResets es) (quiet : es.flatMap CallsEv.down = []) : SendsNoText es := by
  refine List.any_eq_false.mpr fun he inside sends => ?_
  cases he with
  | conn nm x =>
    obtain ⟨_, opens, ev⟩ := x
    obtain ⟨p, t, m, rfl, rfl⟩ := text_on_pair reads (by rw [toHostLog_append]; exact List.mem_append_right _ inside) sends
    obtain ⟨e, member, own⟩ := event_of_host inside
    have down := List.flatMap_eq_nil_iff.mp quiet e member
    have owes := resets e member
    cases e with
    | host =>
      cases List.mem_singleton.mp own
      cases down
    | _ => simp_all [toHostLog, CallsEv.down, CallsEv.OwesReset, HostEv.sendsText, entries, Entry.sendsText]
  | _ => cases sends

theorem noSyn_of_down (reads : HostReads cfgOf secret tolPpm cfg (toHostLog (log ++ es)) cs cookies)
    (quiet : es.flatMap CallsEv.down = []) : NoSyn es = true := by
  refine List.all_eq_true.mpr fun e member => ?_
  split
  · rename_i nm pair opens tx more
    have here : .conn nm ⟨pair, opens, .entry (.sent tx more)⟩ ∈ toHostLog (log ++ es) := by
      obtain ⟨_, _, rfl⟩ := List.append_of_mem member
      simp [toHostLog_append, toHostLog]
    obtain ⟨_, rfl⟩ := sent_on_pair reads here rfl
    cases List.flatMap_eq_nil_iff.mp quiet _ member
  · cases List.flatMap_eq_nil_iff.mp quiet _ member
  · rfl

end TcpLayerTopInv
