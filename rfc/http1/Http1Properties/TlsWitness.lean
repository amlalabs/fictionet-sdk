import Http1Tls
import Tls.Facts.RuntimeStop

/-! # HTTP over TLS: the rules are met by runs that do the work

RFC 9112 9.7 and 9.8 on HTTP's actions over a TLS connection (`TlsTraceOk`),
with the TLS steps as `rfc/tls` states them. A client and a server that
complete the handshake, carry application data, send close_notify and close
meet the rules (`tlsClientRun_ok`, `tlsServerRun_ok`), and their TLS steps are
runs `rfc/tls` accepts (`tlsClientRun_tls`, `tlsServerRun_tls`). A client that
closes without a closure alert is refused (`tlsClientNoAlert_refused`).
-/

namespace Http1Spec.Properties

/-! ## HTTP over TLS

The TLS steps are `rfc/tls`'s own conforming runs (`Tls.RuntimeStop.clientRun`,
`serverRun`, each meeting `Tls.RuntimeStopOk`): the handshake, application data
sent and received, close_notify, the close of the write side. HTTP adds the
close of the connection. -/

/-- The client's actions: `rfc/tls`'s client run, then the close (RFC 9112 9.7,
9.8). -/
def tlsClientRun : List TlsEvent := Tls.RuntimeStop.clientRun.map .tls ++ [.close]

/-- The server's actions: `rfc/tls`'s server run, then the close. -/
def tlsServerRun : List TlsEvent := Tls.RuntimeStop.serverRun.map .tls ++ [.close]

theorem tlsSteps_map (ts : List Tls.RuntimeStep) : tlsSteps (ts.map .tls) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [tlsSteps, List.map_cons, List.filterMap_cons] at ih ⊢; rw [ih]

/-- HTTP's actions that are TLS steps and then the close meet `TlsTraceOk`
when every application data step comes after the client's Finished and before
any closure alert sent, and a closure alert is sent before the close. -/
theorem tlsTraceOk_of_steps (isClient : Bool) (ts : List Tls.RuntimeStep)
    (happ : ∀ i step bs, ts[i]? = some step → step.event = .sendApplicationData bs →
      Tls.MainComplete (Tls.runtimeHistory (ts.take i)) ∧
        ¬ ∃ s ∈ ts.take i, ∃ a, s.event = .sendAlert a ∧ Tls.Alert.IsClosure a.description)
    (hclose : ∃ s ∈ ts, ∃ a, s.event = .sendAlert a ∧ Tls.Alert.IsClosure a.description) :
    TlsTraceOk isClient (ts.map TlsEvent.tls ++ [TlsEvent.close]) := by
  intro pre e post h
  have hpre : pre = (ts.map TlsEvent.tls ++ [TlsEvent.close]).take pre.length := by rw [h]; simp
  have he : (ts.map TlsEvent.tls ++ [TlsEvent.close])[pre.length]? = some e := by rw [h]; simp
  have hnc : ∀ l : List Tls.RuntimeStep, TlsEvent.close ∉ l.map .tls := by simp
  have hnf : ∀ l : List Tls.RuntimeStep, TlsEvent.transportFailure ∉ l.map .tls := by simp
  by_cases hl : pre.length < ts.length
  · have hp : pre = (ts.take pre.length).map .tls := by
      rw [hpre, List.take_append_of_le_length (by simp; omega), List.map_take]
      simp
    have hstep : e = .tls ts[pre.length] := by
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map,
        List.getElem?_eq_getElem hl] at he
      simp only [Option.map_some, Option.some.injEq] at he
      exact he.symm
    rw [hp]
    refine ⟨hnc _, hnf _, ?_, fun hc => (by rw [hstep] at hc; cases hc)⟩
    intro step bs hs hev
    rw [hstep] at hs
    cases hs
    have := happ pre.length _ bs (List.getElem?_eq_getElem hl) hev
    rw [SentClosureAlert, tlsSteps_map]
    simpa using this
  · have hlen : pre.length < ts.length + 1 := by
      have := congrArg List.length h
      simp at this
      omega
    have hn : pre.length = ts.length := by omega
    have hp : pre = ts.map .tls := by
      rw [hpre, hn, List.take_append_of_le_length (by simp)]
      simp
    have hc : e = .close := by
      rw [hn, List.getElem?_append_right (by simp)] at he
      simpa using he.symm
    rw [hp]
    refine ⟨hnc _, hnf _, fun step bs hs => (by rw [hc] at hs; cases hs), fun _ => ?_⟩
    have hs : SentClosureAlert (ts.map .tls) := by
      rw [SentClosureAlert, tlsSteps_map]
      exact hclose
    cases isClient
    · exact Or.inr hs
    · exact hs

theorem tlsClientRun_ok : TlsTraceOk true tlsClientRun := by
  refine tlsTraceOk_of_steps true _ ?_
    ⟨Tls.RuntimeStop.at0 (.sendAlert Tls.RuntimeStop.closeNotify), by simp [Tls.RuntimeStop.clientRun],
      Tls.RuntimeStop.closeNotify, rfl, Or.inl rfl⟩
  intro i step bs hi hev
  rcases i with _|_|_|_|_|_|_|_|i
  any_goals (simp [Tls.RuntimeStop.clientRun, Tls.RuntimeStop.at0] at hi; subst hi; cases hev)
  · refine ⟨⟨Tls.RuntimeStop.e6, by simp [Tls.runtimeHistory, Tls.RuntimeStop.clientRun, Tls.RuntimeStop.at0], rfl, rfl⟩, ?_⟩
    simp [Tls.RuntimeStop.clientRun, Tls.RuntimeStop.at0]
  · rcases i with _|_|_|_|_|_|i
    all_goals (simp [Tls.RuntimeStop.clientRun, Tls.RuntimeStop.at0] at hi)
    all_goals (subst hi; cases hev)

theorem tlsServerRun_ok : TlsTraceOk false tlsServerRun := by
  refine tlsTraceOk_of_steps false _ ?_
    ⟨Tls.RuntimeStop.at0 (.sendAlert Tls.RuntimeStop.closeNotify), by simp [Tls.RuntimeStop.serverRun],
      Tls.RuntimeStop.closeNotify, rfl, Or.inl rfl⟩
  intro i step bs hi hev
  rcases i with _|_|_|_|_|_|_|_|_|_|i
  any_goals (simp [Tls.RuntimeStop.serverRun, Tls.RuntimeStop.at0] at hi; subst hi; cases hev)
  · refine ⟨⟨Tls.RuntimeStop.e6, by simp [Tls.runtimeHistory, Tls.RuntimeStop.serverRun, Tls.RuntimeStop.at0], rfl, rfl⟩, ?_⟩
    simp [Tls.RuntimeStop.serverRun, Tls.RuntimeStop.at0]
  · rcases i with _|_|i
    all_goals (simp [Tls.RuntimeStop.serverRun, Tls.RuntimeStop.at0] at hi)
    all_goals (subst hi; cases hev)

/-- Agreement with `rfc/tls`: the TLS steps of the client's actions are a run
`rfc/tls` accepts, owing nothing at its end. -/
theorem tlsClientRun_tls (transportContinues : Bool) (client : Tls.ClientPolicy) :
    Tls.RuntimeStopOk false transportContinues client (tlsSteps tlsClientRun) := by
  have : tlsSteps tlsClientRun = Tls.RuntimeStop.clientRun := by
    simp [tlsSteps, tlsClientRun, List.filterMap_append]
  rw [this]
  exact Tls.RuntimeStop.clientRun_stopOk transportContinues client

/-- Agreement with `rfc/tls`: the TLS steps of the server's actions are a run
`rfc/tls` accepts, owing nothing at its end. -/
theorem tlsServerRun_tls (transportContinues : Bool) (client : Tls.ClientPolicy) :
    Tls.RuntimeStopOk true transportContinues client (tlsSteps tlsServerRun) := by
  have : tlsSteps tlsServerRun = Tls.RuntimeStop.serverRun := by
    simp [tlsSteps, tlsServerRun, List.filterMap_append]
  rw [this]
  exact Tls.RuntimeStop.serverRun_stopOk transportContinues client

/-- RFC 9112 9.8, "Clients MUST send a closure alert before closing the
connection": a client that completes the handshake and closes without one is
refused. -/
theorem tlsClientNoAlert_refused :
    ¬ TlsTraceOk true ((Tls.RuntimeStop.clientRun.take 7).map TlsEvent.tls ++ [TlsEvent.close]) := by
  intro h
  have := (h ((Tls.RuntimeStop.clientRun.take 7).map TlsEvent.tls) TlsEvent.close [] rfl).2.2.2 rfl
  simp [SentClosureAlert, tlsSteps, Tls.RuntimeStop.clientRun, Tls.RuntimeStop.at0] at this

end Http1Spec.Properties
