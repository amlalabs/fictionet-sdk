import Http1Connection
import Http1Reference

/-! # Field sections the connection witnesses use

Each fact is computed by the decision functions of `Http1Reference`, through
their proved equivalence with the spec's definitions (`Ref.hasExpect100B_iff`,
`Ref.framingF_iff`).
-/

namespace Http1Spec.Properties

def hostA : Field := ⟨str "Host", str "a"⟩

/-- A PUT with one octet of content that waits for 100 (Continue)
(RFC 9110 10.1.1). -/
def putFields : List Field :=
  [hostA, ⟨str "Content-Length", str "1"⟩, ⟨str "Expect", str "100-continue"⟩]

/-- A GET that asks the server to close after its response (RFC 9112 9.6). -/
def getCloseFields : List Field := [hostA, ⟨str "Connection", str "close"⟩]

theorem connect_ne_put : str "CONNECT" ≠ str "PUT" := by decide
theorem connect_ne_get : str "CONNECT" ≠ str "GET" := by decide
theorem put_ne_connect : str "PUT" ≠ str "CONNECT" := by decide
theorem get_ne_connect : str "GET" ≠ str "CONNECT" := by decide
theorem http11_ne_http10 : http11 ≠ http10 := by decide

theorem no_connection_option {fs : List Field} (opt : Bytes)
    (h : combinedValue fs (str "Connection") = none) : ¬ hasConnectionOption fs opt := by
  rintro ⟨v, _, hv, _⟩
  rw [h] at hv
  cases hv

theorem putFields_noConnection : combinedValue putFields (str "Connection") = none := by decide

/-- The PUT does not end the connection (RFC 9112 6.1, 9.3). -/
theorem putFields_persist : ¬ closeRequired strictChoices http11 putFields := by
  have hte : countOf putFields (str "Transfer-Encoding") = 0 := by decide
  rintro (h | h)
  · rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  · exact h ⟨no_connection_option _ putFields_noConnection, Or.inl rfl⟩

theorem put_expects : hasExpect100 putFields := (Ref.hasExpect100B_iff putFields).mp (by decide)

theorem put_framing : Framing strictChoices ⟨true, [], 0, putFields⟩ (.ok (.length 1)) :=
  (Ref.framingF_iff _ _ _).mpr (by rfl)

theorem getClose_closes : hasConnectionOption getCloseFields (str "close") :=
  (Ref.hasConnOptB_iff _ _).mp (by decide)

/-- A response with no content that closes the connection (RFC 9112 9.6). -/
def respCloseFields : List Field :=
  [⟨str "Connection", str "close"⟩, ⟨str "Content-Length", str "0"⟩]

/-- A response with no content. -/
def respEmptyFields : List Field := [⟨str "Content-Length", str "0"⟩]

theorem respClose_closes : hasConnectionOption respCloseFields (str "close") :=
  (Ref.hasConnOptB_iff _ _).mp (by decide)

theorem respClose_ends : responseEnds strictChoices http11 respCloseFields false :=
  Or.inr (Or.inl fun h => h.1 respClose_closes)

/-- A response without "close" to an HTTP/1.1 request keeps the connection
(RFC 9112 9.3). -/
theorem keeps_of_noConnection {fs : List Field}
    (hc : combinedValue fs (str "Connection") = none)
    (hte : countOf fs (str "Transfer-Encoding") = 0) :
    ¬ responseEnds strictChoices http11 fs false := by
  rintro (h | h | h)
  · cases h
  · exact h ⟨no_connection_option _ hc, Or.inl rfl⟩
  · rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · cases h
    · omega

theorem respEmpty_keeps : ¬ responseEnds strictChoices http11 respEmptyFields false :=
  keeps_of_noConnection (by decide) (by decide)

theorem nil_keeps : ¬ responseEnds strictChoices http11 [] false :=
  keeps_of_noConnection (by decide) (by decide)

end Http1Spec.Properties
