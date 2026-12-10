class TokenWrapper extends Token {
    int kind;
    TokenWrapper(int kind, String image) { 
        this.kind = kind; 
        this.image = image; 
        this.beginLine = 0; 
        this.beginColumn = 0; 
    }
}
