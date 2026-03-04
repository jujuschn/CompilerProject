%{
open Ast

let loc (startpos:Lexing.position) (endpos:Lexing.position) (elt:'a) : 'a node =
  { elt ; loc=Range.mk_lex_range startpos endpos }

%}

/* Declare your tokens here. */
%token EOF
%token NULL
%token <int64>  INT
%token <string> STRING
%token <string> IDENT
%token <bool>   BOOL 

%token TINT     /* int */
%token TVOID    /* void */
%token TSTRING  /* string */
%token TBOOL    /* boolean */ (* 10 *)

%token GLOBAL   /* global */
%token IF       /* if */
%token ELSE     /* else */
%token FOR      /* for  */
%token WHILE    /* while */
%token RETURN   /* return */
%token VAR      /* var */
%token NEW      /* new */ 

%token PLUS     /* + */
%token DASH     /* - */ (* 20 *)
%token STAR     /* * */
%token SHL      /* << */ 
%token SHR      /* >> */ 
%token SAR      /* >>> */ 
%token EQEQ     /* == */
%token NEQ      /* != */ 
%token LT       /* < */
%token GT       /* > */ 
%token LE       /* <= */ 
%token GE       /* >= */ (* 30 *) 
%token LAND     /* & equiv && */ 
%token LOR      /* | equiv ||*/ 
%token BAND     /* [&] */ 
%token BOR      /* [|] */
%token EQ       /* = */

%token TILDE    /* ~ */
%token BANG     /* ! */

%token SEMI     /* ; */
%token COMMA    /* , */
%token LPAREN   /* ( */ (* 40 *) 
%token RPAREN   /* ) */
%token LBRACKET /* [ */
%token RBRACKET /* ] */
%token LBRACE   /* { */
%token RBRACE   /* } */ (*45) *) 





(* | Shlq -> "shlq" | Sarq -> "sarq" | Shrq -> "shrq" *)

(* associativity:
   - same line: same assoc precedence 
   - lower listing: stronger precedence 

   eg: 
   %left PLUS DASH
   %left STAR

   => + and - and * are left assoc 
      * higher precedence than +, - 
*)

(* TODO: complete declarations *)
%left BOR         /* 20 */ 
%left BAND        /* 30 */ 
%left LOR         /* 40 */
%left LAND        /* 50 */ 
%left EQEQ NEQ    /* 60 */ 
%left LT GT LE GE /* 70 */ 
%left SHL SHR SAR /* 80 */ 
%left PLUS DASH   /*  90 */
%left STAR        /* 100 */
%nonassoc BANG
%nonassoc TILDE
%nonassoc LBRACKET
%nonassoc LPAREN

/* ---------------------------------------------------------------------- */

%start prog
%start exp_top
%start stmt_top
%type <Ast.exp Ast.node> exp_top
%type <Ast.stmt Ast.node> stmt_top

%type <Ast.prog> prog
%type <Ast.exp Ast.node> exp
%type <Ast.stmt Ast.node> stmt
%type <Ast.block> block
%type <Ast.ty> ty
%%

exp_top:
  | e=exp EOF { e }

stmt_top:
  | s=stmt EOF { s }

prog:
  | p=list(decl) EOF  { p }

decl:
  | GLOBAL name=IDENT EQ init=gexp SEMI
    { Gvdecl (loc $startpos $endpos { name; init }) }
  | frtyp=ret_ty fname=IDENT LPAREN args=arglist RPAREN body=block
    { Gfdecl (loc $startpos $endpos { frtyp; fname; args; body }) }

arglist:
  | l=separated_list(COMMA, pair(ty,IDENT)) { l }
    
ty:
  | TINT   { TInt }
  | TBOOL  { TBool }
  | r=rtyp { TRef r } 

%inline ret_ty:
  | TVOID  { RetVoid }
  | t=ty   { RetVal t }

%inline rtyp:
  | TSTRING { RString }
  | t=ty LBRACKET RBRACKET { RArray t }

%inline bop: /* done */ 
  | PLUS   { Add }
  | DASH   { Sub }
  | STAR   { Mul }
  | EQEQ   { Eq }
  | LT     { Lt }
  | LE     { Lte }
  | GT     {Gt}
  | GE     {Gte}
  | BAND   {IAnd}
  | BOR    {IOr}
  | LAND   {And}
  | LOR    {Or}
  | NEQ    {Neq}
  | SHL    {Shl}
  | SHR    {Shr}
  | SAR    {Sar}


%inline uop: /* done */ 
  | DASH  { Neg }
  | BANG  { Lognot }
  | TILDE { Bitnot }

gexp: /* done */ 
  | i=INT        { loc $startpos $endpos @@ CInt i }
  | str=STRING   { loc $startpos $endpos @@ CStr str }
  | t=rtyp NULL  { loc $startpos $endpos @@ CNull t }
  | b= BOOL      { loc $startpos $endpos @@ CBool b }
  | NEW t=ty LBRACKET RBRACKET LBRACE gexp_lst=separated_list(COMMA, exp) RBRACE 
                 { loc $startpos $endpos @@ CArr(t, gexp_lst)}
  | NEW t=ty LBRACKET e=exp RBRACKET
                 { loc $startpos $endpos @@ NewArr(t, e) }

lhs:  /* done */ 
  | id=IDENT            { loc $startpos $endpos @@ Id id }
  | e=exp LBRACKET i=exp RBRACKET
                        { loc $startpos $endpos @@ Index (e, i) }

exp:
  | id=IDENT            { loc $startpos $endpos @@ Id id }
  | i=INT               { loc $startpos $endpos @@ CInt i }
  | t=rtyp NULL         { loc $startpos $endpos @@ CNull t }
  | e=exp LBRACKET i=exp RBRACKET
                        { loc $startpos $endpos @@ Index (e, i) }
  | e1=exp b=bop e2=exp { loc $startpos $endpos @@ Bop (b, e1, e2) }
  | u=uop e=exp         { loc $startpos $endpos @@ Uop (u, e) }
  | e=exp LPAREN es=separated_list(COMMA, exp) RPAREN
                        { loc $startpos $endpos @@ Call (e,es) }
  | LPAREN e=exp RPAREN { e }


  | b=BOOL              { loc $startpos $endpos @@ CBool b}
  | str=STRING          { loc $startpos $endpos @@ CStr str} 
  | NEW t=ty LBRACKET RBRACKET LBRACE exp_lst=separated_list(COMMA, exp) RBRACE 
                        { loc $startpos $endpos @@ CArr (t, exp_lst)}
  | NEW t=ty LBRACKET e=exp RBRACKET
                        { loc $startpos $endpos @@ NewArr (t, e)}


vdecl: /* done */ 
  | VAR id=IDENT EQ init=exp { (id, init) }

stmt:  /* done */ 
  | d=vdecl SEMI        { loc $startpos $endpos @@ Decl(d) }
  | p=lhs EQ e=exp SEMI { loc $startpos $endpos @@ Assn(p,e) }
  | e=exp LPAREN es=separated_list(COMMA, exp) RPAREN SEMI
                        { loc $startpos $endpos @@ SCall (e, es) }
  | ifs=if_stmt         { ifs }
  | RETURN SEMI         { loc $startpos $endpos @@ Ret(None) }
  | RETURN e=exp SEMI   { loc $startpos $endpos @@ Ret(Some e) }
  | FOR LPAREN decls=separated_list(COMMA, vdecl) SEMI e=option(exp) SEMI stm=option(stmt) RPAREN blk=block
                        { loc $startpos $endpos @@ For(decls, e, stm, blk)}
  | WHILE LPAREN e=exp RPAREN b=block  
                        { loc $startpos $endpos @@ While(e, b) } 

block:
  | LBRACE stmts=list(stmt) RBRACE { stmts }

if_stmt: (* done *)
  | IF LPAREN e=exp RPAREN b1=block b2=else_stmt
    { loc $startpos $endpos @@ If(e,b1,b2) }

else_stmt: (* done *) 
  | (* empty *)       { [] }
  | ELSE b=block      { b }
  | ELSE ifs=if_stmt  { [ ifs ] }