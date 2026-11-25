import TcpLayerTopFrameTrans
import TcpLayerTopHandshakeSynRecvRstObs

/-! # The Karn field across an event that sends no stream octets (`TcpLayerTopFrameKarn`)

`karn_sync` quantifies over the indices of the endpoint log: the RTT sample
in flight is a segment sent once (`sentOnce`), and with Timestamps off every
segment sent once and still outstanding is followed by an RTT sample, a loss
or timer event, or a retransmission. An event appended to the log that is
not a send of stream octets (`NotStreamSend`: an arrival, a reset, a report,
a timer event) adds no index any of these quantify over and keeps every
witness at its index, so `karn_kept_snoc` keeps the group `karnF`; the two
event classes get it as `rxQuiet_karn` and `txQuiet_karn`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The endpoint entry `e` appended to `tr` is no send of stream octets. -/
def NotStreamSend (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) : Prop :=
  ∀ z mz, e = .sent z mz → streamSend a (proj tr) z.seg = false

/-- An index of `l ++ [e]` holding a send of stream octets is an index of `l`. -/
private theorem lt_of_snoc_send {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (he : NotStreamSend a tr e) {k : Nat} {z : Tx} {mz : SendMore}
    (hk : (tr ++ [e])[k]? = some (.sent z mz))
    (hss : streamSend a (proj ((tr ++ [e]).take k)) z.seg = true) : k < tr.length := by
  have hlt : k < (tr ++ [e]).length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_singleton] at hlt
  by_contra hge
  have hkl : k = tr.length := by omega
  subst hkl
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at hk
  rw [List.take_left' rfl] at hss
  rw [he z mz hk] at hss
  cases hss

/-- An event that sends no stream octets keeps the Karn field for every row. -/
theorem karn_kept_snoc {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (he : NotStreamSend inc.agreed (entries inc.log) e) :
    Obs.karnF.Kept nm l inc l' [.entry e] := by
  simp only [Obs.Kept, keptOf]
  intro Bf Rn bR bM eR eM lwB lwE row h
  have hent : entries (Inc.appendOwn inc [.entry e]).log = entries inc.log ++ [e] := by
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
  dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
  rw [hent]
  intro hft
  obtain ⟨hk1, hk2⟩ := h hft
  refine ⟨fun hact_k => ?_, fun hoff hfa i s n hilt hi hss hso y hy1 hy2 hocc => ?_⟩
  · obtain ⟨h1, h2, i, s, n, hilt, hi, ht, hss, hso, hocc⟩ := hk1 hact_k
    refine ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc_lt hilt]; exact hi, ht,
      by rw [take_snoc_of_le (Nat.le_of_lt hilt)]; exact hss, ?_, hocc⟩
    intro j hjlt hji z mz hj hss' y hy hall
    have hjlt' : j < (entries inc.log).length := lt_of_snoc_send he hj hss'
    rw [getElem?_snoc_lt hjlt'] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hjlt')] at hss'
    exact hso j hjlt' hji z mz hj hss' y hy (fun l0 hl1 hl2 => by
      have := hall l0 hl1 hl2
      rwa [take_snoc_of_le (by omega)] at this)
  · have hlt_i : i < (entries inc.log).length := lt_of_snoc_send he hi hss
    rw [getElem?_snoc_lt hlt_i] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt_i)] at hss
    have hso0 : sentOnce inc.agreed (entries inc.log) i s := by
      intro j hjlt hji z mz hj hss' y0 hy0 hall
      exact hso j (by simp; omega) hji z mz (by rw [getElem?_snoc_lt hjlt]; exact hj)
        (by rw [take_snoc_of_le (Nat.le_of_lt hjlt)]; exact hss') y0 hy0 (fun l0 hl1 hl2 => by
          rw [take_snoc_of_le (by omega)]; exact hall l0 hl1 hl2)
    rcases hk2 hoff hfa i s n hlt_i hi hss hso0 y hy1 hy2 hocc with
      ⟨k, t1, r, hik, hkl, hk⟩ | ⟨k, e0, hik, hkl, hk, hmatch_e⟩
    · exact Or.inl ⟨k, t1, r, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · refine Or.inr ⟨k, e0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
      cases e0 with
      | sent z mz => rw [take_snoc_of_le (Nat.le_of_lt hkl)]; exact hmatch_e
      | _ => exact hmatch_e

/-- An arrival keeps the Karn field. -/
theorem rxQuiet_karn {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Rx}
    {m : RecvMore} : Obs.karnF.Kept nm l inc l' [.entry (.received x m)] :=
  karn_kept_snoc (fun _ _ h => by cases h)

/-- A reset keeps the Karn field. -/
theorem txQuiet_karn {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Tx}
    {m : SendMore} (hq : TcpLayerTopHandshakeSynRecvRstObs.QuietRst x) :
    Obs.karnF.Kept nm l inc l' [.entry (.sent x m)] :=
  karn_kept_snoc (fun z mz h => by
    injection h with hz _
    subst hz
    exact TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet _ x hq _)

end TcpLayerTopFrame
