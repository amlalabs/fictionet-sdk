import Http3.Facts.Message
import Http3.Witnesses.Fixtures
import HttpSemantics.Witnesses.Fixtures

section

namespace Http3Spec
/-- H3_REQUEST_REJECTED from a client on a request stream reset means H3_NO_ERROR unless
the server asked for it (§4.1.1, §8); from a server it is the code itself, on a reset
or a STOP_SENDING. -/
example : codeMeanings .server (.resetStream .request) false 0x010b = [.noError] ∧
    codeMeanings .server (.resetStream .request) true 0x010b = [.requestRejected] ∧
    codeMeanings .client (.resetStream .request) false 0x010b = [.requestRejected] ∧
    codeMeanings .client (.stopSending .request) false 0x010b = [.requestRejected] := by
  decide +kernel

/-- H3_MISSING_SETTINGS on a stream reset means H3_NO_ERROR (§6.2.1, §8). -/
example : codeMeanings .client (.resetStream .request) false 0x010a = [.noError] := by decide +kernel

/-- A HEADERS frame after the trailers requires H3_FRAME_UNEXPECTED alone (§4.1). -/
example : (msgFrame .request { phase := .trailers } 0x01 0 []).1 = [.conn .frameUnexpected] := by
  decide +kernel

/-- Once CONNECT has completed, a HEADERS frame requires H3_FRAME_UNEXPECTED (§4.4). -/
example : (msgFrame .response { phase := .body, tunnel := true } 0x01 0 []).1 =
    [.conn .frameUnexpected] := by decide +kernel

/-- A whole sending history cannot begin in the body phase and send an empty FIN
without ever sending request headers (§4.1, §6.1). -/
example : ¬ MessageSendHistoryOk .request { phase := .body } [] (some .fin) false := by
  simp [MessageSendHistoryOk]

namespace Examples
end Examples
end Http3Spec

end

section

namespace Http3Spec.Message
open HttpSemantics
namespace Examples
example : sendCheck (context "POST") (.request (ascii "POST")) none
    (request "POST" ++ lengthField "2") 2 [] = true ∧
    sendCheck (context "POST") (.request (ascii "POST")) none
      (request "POST" ++ lengthField "2") 1 [] = false := by decide +kernel

example : sendCheck (context "HEAD") (.response (ascii "HEAD") 200) (some 123)
    (response "200" ++ lengthField "123") 0 [] = true ∧
    sendCheck (context "HEAD") (.response (ascii "HEAD") 200) none
      (response "200" ++ lengthField "123") 0 [] = false ∧
    sendCheck (context "HEAD") (.response (ascii "HEAD") 200) (some 123)
      (response "200" ++ lengthField "123") 1 [] = false := by decide +kernel

example : sendCheck (context "GET") (.response (ascii "GET") 304) (some 123)
    (response "304" ++ lengthField "123") 0 [] = true ∧
    sendCheck (context "GET") (.response (ascii "GET") 205) none
      (response "205" ++ lengthField "1") 0 [] = false := by decide +kernel

example : sendCheck (context "TRACE") (.request (ascii "TRACE")) none (request "TRACE") 0 [] = true ∧
    sendCheck (context "TRACE") (.request (ascii "TRACE")) none (request "TRACE") 1 [] = false ∧
    sendCheck (context "TRACE") (.request (ascii "TRACE")) none
      (request "TRACE" ++ Fields.projectFields [field "authorization" "secret"]) 0 [] = false := by decide +kernel

example : sendCheck (context "OPTIONS") (.request (ascii "OPTIONS")) none (request "OPTIONS") 1 [] = false ∧
    sendCheck (context "OPTIONS") (.request (ascii "OPTIONS")) none
      (request "OPTIONS" ++ Fields.projectFields [field "content-type" "text/plain"]) 1 [] = true := by decide +kernel

example : sendCheck (context "POST") (.request (ascii "POST")) none (request "POST") 0
    (Fields.projectFields [field "x-check" "ok"]) = true ∧
    sendCheck (context "POST") (.request (ascii "POST")) none (request "POST") 0
      (lengthField "0") = false ∧
    sendCheck (context "POST") (.request (ascii "POST")) none
      (request "POST" ++ Fields.projectFields [field "x-check" "before"]) 0
      (Fields.projectFields [field "x-check" "after"]) = false := by decide +kernel

example : receiveCheck (.request (ascii "POST")) (some (ascii "example.com"))
    (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2, 02") 2 [] = true ∧
    sendCheck (context "POST") (.request (ascii "POST")) none
      (request "POST" ++ lengthField "2, 02") 2 [] = false ∧
    receiveCheck (.request (ascii "POST")) (some (ascii "example.com"))
      (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2,,2") 2 [] = false := by decide +kernel

example : receiveCheck (.request (ascii "GET")) none (fun _ => false) (fun _ => false)
    (request "GET") 0 [] = false ∧
    receiveCheck (.response (ascii "GET") 101) none (fun _ => false) (fun _ => false)
      (response "101") 0 [] = false := by decide +kernel

example : (receiveResult (.request (ascii "POST")) (some (ascii "example.com"))
    (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2") 1 []).error =
      some ⟨.stream, 0x10e, false⟩ := by decide +kernel

example : ReceiveMessage .http3 (.request (ascii "POST")) (some (ascii "example.com"))
    (fun _ => false) (fun _ => false)
    [.headers (request "POST" ++ lengthField "2"), .data [Wire.byte 1], .data [Wire.byte 2]]
    [Wire.byte 1, Wire.byte 2] []
    (receiveResult (.request (ascii "POST")) (some (ascii "example.com"))
      (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2") 2 []) := by
  exact receiveResult_meets _ _ _ _ _ _ _ _ (.data (.data .nil))

end Examples

#print axioms sendCheck_meaning
#print axioms send_count_ext
#print axioms receiveCheck_meaning
#print axioms receiveResult_meets

end Http3Spec.Message

end
