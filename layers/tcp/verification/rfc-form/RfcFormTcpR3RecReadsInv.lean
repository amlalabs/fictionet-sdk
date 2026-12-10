import RfcFormTcpR3Traces

/-! # `RecReads` inversion helpers for the witnesses -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## `RecReads` inversion helpers (quantifying over ALL `cs`) -/

theorem phase_sent_syn (a : Agreed) (tx : Tx)
    (hsyn : tx.seg.header.flags.syn = true) :
    phase a [.sent tx] = .synSent := by
  have hest : established a [.sent tx] = false := rfl
  have hps : peerSyn [.sent tx] = none := rfl
  have hos : (ourSyns [.sent tx]).isEmpty = false := by
    simp [ourSyns, txs, Event.tx?, Segment.isSyn, hsyn]
  simp [phase, hest, hps, hos]

theorem ended_sent_syn (tx : Tx) : ended [.sent tx] = false := rfl

/-- Any `RecReads` decomposition of a 2-event `[openActive, syn]` sub-log must
place both events in a single fresh incarnation `c` whose `c.pair = p`, so
`stateOf cs 2 aw` holds `[p]` regardless of which `cs` witness is chosen. -/
theorem recReads_openActive_syn_tcbs {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t1 : Nat} {la : Option AddressesRoutes.Address} {b : Bool} {r : Option (List Nat)}
    {tx : Tx} {sm : SendMore} {p : Pair AddressesRoutes.Address}
    {xOpen xSyn : Tagged Unit}
    (hOpen : xOpen.ev = .entry (.user t1 (.openActive la b r)))
    (hSyn : xSyn.ev = .entry (.sent tx sm))
    (hPair : xSyn.pair = some p)
    (hFlag : tx.seg.header.flags.syn = true)
    {cs : List (Inc Unit)} {s : Inc Unit → Nat → List (Option Bool)} {h₀ : Inc Unit → Bool}
    (hrr : RecReads cfgOf secret tolPpm cfg [xOpen, xSyn] cs s h₀)
    (aw : Option (Awaits AddressesRoutes.Address)) :
    (stateOf cs 2 aw).tcbs = [p] := by
  obtain ⟨⟨c, rest, rfl, -, hcar⟩, hlink, -, -, -, hlog, -, htags, -⟩ := hrr
  have hrest_nil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ =>
      exfalso
      have hend : ended c.proto = true := hlink.1.1
      simp only [List.map_cons, List.flatten_cons, List.map_nil] at hlog
      cases hown : c.own with
      | nil =>
        have hp : c.proto = [] := by simp [Conn.proto, Conn.log, hcar, hown, entries, proj]
        rw [hp, ended_nil] at hend; cases hend
      | cons e1 l1 =>
        rw [hown] at hlog
        simp only [List.cons_append, List.cons.injEq] at hlog
        rcases hlog with ⟨he1, hlog1⟩
        cases l1 with
        | nil =>
          have hp : c.proto = [] := by
            simp [Conn.proto, Conn.log, hcar, hown, ← he1, hOpen, entries, proj, Entry.event?]
          rw [hp, ended_nil] at hend; cases hend
        | cons e2 l2 =>
          simp only [List.cons_append, List.cons.injEq] at hlog1
          rcases hlog1 with ⟨he2, hlog2⟩
          cases l2 with
          | nil =>
            have hp : c.proto = [.sent tx] := by
              simp only [Conn.proto, Conn.log, hcar, hown, ← he1, ← he2, hOpen, hSyn, proj]
              rfl
            rw [hp, ended_sent_syn] at hend; cases hend
          | cons _ _ =>
            simp at hlog2
  subst hrest_nil
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hlog
  have hlen : c.own.length = 2 := by rw [← hlog]; rfl
  obtain ⟨c', hinc, htok⟩ := htags 1 xSyn rfl
  simp only [incAt, hlen, show (1 : Nat) < 2 by decide, ↓reduceIte, Option.some.injEq] at hinc
  subst hinc
  have hcp : c.pair = p := (htok.1 p hPair).symm
  have htake : c.own.take 2 = [xOpen.ev, xSyn.ev] := by
    rw [← hlog]; simp
  simp only [stateOf, current, hcar, List.nil_append, htake, hOpen, hSyn]
  have hproj : proj (entries ([.entry (.user t1 (.openActive la b r)), .entry (.sent tx sm)] : List (Ev Unit))) =
      [.sent tx] := rfl
  rw [hproj, ended_sent_syn, phase_sent_syn c.agreed tx hFlag]
  simp [hcp]

/-- Any `RecReads` decomposition of a 1-event `[evOpenActiveNone p1 t]` sub-log
forces the incarnation at index `0` to have `c.pair = p1` (port and remote
socket from `OpensOk`, local address from `OpenOk` via `network c.pair = some net`). -/
theorem recReads_openActiveNone_pair {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t : Nat} {cs : List (Inc Unit)} {s : Inc Unit → Nat → List (Option Bool)} {h₀ : Inc Unit → Bool}
    (hrr : RecReads cfgOf secret tolPpm cfg [evOpenActiveNone p1 t] cs s h₀) :
    ∃ c, incAt cs 0 = some c ∧ c.pair = p1 := by
  obtain ⟨⟨c0, rest, rfl, -, hcar⟩, hlink, -, -, -, hlog, -, htags, hoks⟩ := hrr
  have hrest_nil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ =>
      exfalso
      have hend : ended c0.proto = true := hlink.1.1
      simp only [List.map_cons, List.flatten_cons, List.map_nil] at hlog
      cases hown : c0.own with
      | nil =>
        have hp : c0.proto = [] := by simp [Conn.proto, Conn.log, hcar, hown, entries, proj]
        rw [hp, ended_nil] at hend; cases hend
      | cons e1 l1 =>
        rw [hown] at hlog
        simp only [List.cons_append, List.cons.injEq] at hlog
        rcases hlog with ⟨he1, hlog1⟩
        cases l1 with
        | nil =>
          have hp : c0.proto = [] := by
            simp [Conn.proto, Conn.log, hcar, hown, ← he1, evOpenActiveNone, entries, proj, Entry.event?]
          rw [hp, ended_nil] at hend; cases hend
        | cons _ _ => simp at hlog1
  subst hrest_nil
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hlog
  obtain ⟨c, hinc, htok⟩ := htags 0 (evOpenActiveNone p1 t) rfl
  have hmem : c ∈ [c0] := incAt_mem [c0] 0 c hinc
  rw [List.mem_singleton] at hmem
  subst hmem
  have hopens : c.pair.localSocket.port = p1.localSocket.port ∧ c.pair.remoteSocket = p1.remoteSocket :=
    htok.2.2.2
  obtain ⟨net, hnet, -, htr⟩ := hoks c List.mem_cons_self
  have hopenOk : OpenOk net (entries c.log) := htr.open_ok
  have hclog : entries c.log = [.user t (.openActive (some addr1) false none)] := by
    simp [Conn.log, hcar, ← hlog, evOpenActiveNone, p1, entries]
  rw [hclog] at hopenOk
  have hnetLocal : net.localAddress = addr1 :=
    (hopenOk.1 0 t (.openActive (some addr1) false none) rfl).1 addr1 (Or.inl ⟨false, none, rfl⟩) |>.1
  have hlocalAddr : c.pair.localSocket.address = addr1 := by
    unfold network at hnet
    cases hla : c.pair.localSocket.address <;> cases hra : c.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet
    · subst hnet; simpa [Network.localAddress] using hnetLocal
    · subst hnet; simpa [Network.localAddress] using hnetLocal
  have hpairEq : c.pair = p1 := by
    cases hcp : c.pair with
    | mk ls rs =>
      cases ls with
      | mk la lp =>
        simp only [hcp] at hopens hlocalAddr
        rcases hopens with ⟨hlp, hrs⟩
        subst hlocalAddr; subst hlp; subst hrs; rfl
  exact ⟨c, hinc, hpairEq⟩

end R3Witnesses
end TcpProtoSpec
