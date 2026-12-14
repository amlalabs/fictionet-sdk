module

/-! Verbatim RFC quotes for `SignatureBase` (part 5). -/

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
-/
